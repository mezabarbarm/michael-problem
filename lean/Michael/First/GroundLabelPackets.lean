module

public import Michael.First.GroundLabelColors

/-!
# Finite packets of colors

A packet at a coordinate is a subset of the allowed colors whose
size is bounded by the smaller width. Intersecting an arbitrary
slalom with the alphabets gives a word of packets.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundBinarySupport (f o U : M) : Prop :=
  ∀ j, belongs j U ↔ graphAt f j o

def groundBinarySupportF (f o U : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) U.castSucc) (graphAtF f.castSucc (Fin.last n) o.castSucc))

theorem realize_groundBinarySupport (f o U : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundBinarySupportF f o U).Realize env vec ↔ groundBinarySupport (vec f) (vec o) (vec U) :=
      by
  simp only [groundBinarySupportF, groundBinarySupport, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_belongs, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelPacketRow (E g i V : M) : Prop :=
  ∃ S a, graphAt E i S ∧ graphAt g i a ∧ ∀ U, belongs U V ↔ isSubset U S ∧ embeds U a

def groundLabelPacketRowF (E g i V : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (exQ (graphAtF E.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc ⊓ (graphAtF
    g.castSucc.castSucc i.castSucc.castSucc (Fin.last (n+1)) ⊓ allQ (iffQ (belongsF (Fin.last
    (n+2)) (l3 V)) ((isSubsetF (Fin.last (n+2)) (Fin.last n).castSucc.castSucc ⊓ embedsF (Fin.last
    (n+2)) (Fin.last (n+1)).castSucc))))))

theorem realize_groundLabelPacketRow (E g i V : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPacketRowF E g i V).Realize env vec ↔ groundLabelPacketRow (vec E) (vec g) (vec i)
      (vec V) := by
  simp only [groundLabelPacketRowF, groundLabelPacketRow, exQ, allQ, iffQ,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_graphAt, realize_belongs, realize_isSubset,
    realize_embeds, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelPacketClip (E I i U : M) : Prop :=
  ∃ S V, graphAt E i S ∧ graphAt I i V ∧ ∀ a, belongs a U ↔ belongs a S ∧ belongs a V

def groundLabelPacketClipF (E I i U : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (exQ (graphAtF E.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc ⊓ (graphAtF
    I.castSucc.castSucc i.castSucc.castSucc (Fin.last (n+1)) ⊓ allQ (iffQ (belongsF (Fin.last
    (n+2)) (l3 U)) ((belongsF (Fin.last (n+2)) (Fin.last n).castSucc.castSucc ⊓ belongsF (Fin.last
    (n+2)) (Fin.last (n+1)).castSucc))))))

theorem realize_groundLabelPacketClip (E I i U : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPacketClipF E I i U).Realize env vec ↔ groundLabelPacketClip (vec E) (vec I) (vec
      i) (vec U) := by
  simp only [groundLabelPacketClipF, groundLabelPacketClip, exQ, allQ, iffQ,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_graphAt, realize_belongs, Fin.snoc_last,
    Fin.snoc_castSucc]

structure groundLabelPackets (w B E g P D : M) : Prop where
  omega : omegaSet w
  alphabet : groundLabelAlphabet w B E
  width : groundWidth w g
  powerset : powerSet P B
  packets : groundLabelAlphabet w P D
  row : ∀ i V, graphAt D i V → groundLabelPacketRow E g i V

variable [M ⊨ ZFC.theory] {w X B E C H z y i a b R p P D I U V g : M}

theorem groundFinite.powerset (hw : omegaSet w) (hB : groundFinite B w)
    (hP : powerSet P B) : groundFinite P w := by
  obtain ⟨i,hi,hBi⟩ := hB
  obtain ⟨Q,hQ⟩ := ground_powerset i
  obtain ⟨e,he,he'⟩ := hw.1.1
  obtain ⟨o,_,ho⟩ := hw.1.2 e he
  obtain ⟨A,hA⟩ := doubleton_exists e o
  obtain ⟨X,hX,_⟩ := ground_functions i A
  obtain ⟨n,hn,hXn⟩ := hX.binary_finite hw hA hi
  obtain ⟨F,hF,hF'⟩ := ground_definable_function X Q
    (groundBinarySupportF 1 0 2) ![o] (fun f => groundBinarySupport f o)
    (fun _ _ => realize_groundBinarySupport _ _ _ _ _) (by
      intro f hf
      have hf' : functionOn f i := ⟨A,(hX _).mp hf⟩
      obtain ⟨S,hS⟩ := ground_separate i (graphAtF 0 2 1) ![f,o]
      simp only [realize_graphAt] at hS
      have hs : groundBinarySupport f o S := fun j =>
        (hS _).trans ⟨And.right,fun h => ⟨hf'.domain h,h⟩⟩
      exact ⟨S,hs,fun T ht => extensionality fun j => (ht j).trans (hs j).symm⟩)
    (by
      intro f hf U hu
      exact (hQ _).mpr fun j hj => functionOn.domain (f := f) (A := i) ⟨A,(hX _).mp hf⟩
        ((hu j).mp hj))
  have hsur : surjectiveGraph F X Q := by
    refine ⟨hF,?_⟩
    intro U hu
    obtain ⟨f,hf,heq⟩ := ground_uniformize i
      ((belongsF 3 0 ⊓ sameF 4 1) ⊔ (notQ (belongsF 3 0) ⊓ sameF 4 2)) ![U,o,e] (by
        intro j _
        simp only [notQ,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
          BoundedFormula.realize_not,realize_belongs,realize_same]
        by_cases h : belongs j U
        · exact ⟨o,.inl ⟨h,rfl⟩⟩
        · exact ⟨e,.inr ⟨h,rfl⟩⟩)
    simp only [notQ,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
      BoundedFormula.realize_not,realize_belongs,realize_same] at heq
    change ∀ j x, graphAt f j x → (belongs j U ∧ x = o) ∨ (¬ belongs j U ∧ x = e) at heq
    have hfX := (hX f).mpr (hf.bounded_by (by
      intro j x hx
      apply (hA _).mpr
      exact (heq j x hx).elim (fun h => .inr h.2) (fun h => .inl h.2)))
    refine ⟨f,hfX,(hF' f hfX U).mpr ?_⟩
    intro j
    constructor
    · intro hj
      obtain ⟨x,hx,_⟩ := hf.entry ((hQ _).mp hu j hj)
      rcases heq j x hx with ⟨_,hx'⟩ | ⟨hn,_⟩
      · exact hx' ▸ hx
      · exact (hn hj).elim
    · intro hj
      rcases heq _ _ hj with ⟨h,_⟩ | ⟨_,hoe⟩
      · exact h
      · exact (he' _ (hoe ▸ (ho e).mpr (.inr rfl))).elim
  exact ⟨n,hn,((hBi.powersets hP hQ).trans hsur.reverse).trans hXn⟩

theorem groundLabelAlphabet.packets (hw : omegaSet w)
    (hE : groundLabelAlphabet w B E) (hg : groundWidth w g) :
    ∃ P D, groundLabelPackets w B E g P D := by
  obtain ⟨P,hP⟩ := ground_powerset B
  obtain ⟨D,hD,he⟩ := ground_uniformize w
    (groundLabelPacketRowF 0 1 2 3) ![E,g] (by
      intro i hi
      obtain ⟨S,hS,_⟩ := hE.1.entry hi
      obtain ⟨a,_,ha,_⟩ := hg.1.2 i hi
      obtain ⟨Q,hQ⟩ := ground_powerset S
      obtain ⟨V,hV⟩ := ground_separate Q (embedsF 1 0) ![a]
      simp only [realize_groundLabelPacketRow]
      refine ⟨V,S,a,hS,ha,?_⟩
      intro U
      change belongs U V ↔ isSubset U S ∧ embeds U a
      simp only [hV,hQ,realize_embeds]
      rfl)
  simp only [realize_groundLabelPacketRow] at he
  change ∀ i V, graphAt D i V → groundLabelPacketRow E g i V at he
  refine ⟨P,D,hw,hE,hg,hP,⟨hD,?_⟩,he⟩
  intro i V hV
  obtain ⟨S,a,hS,_,hrow⟩ := he i V hV
  obtain ⟨hsb,hfin,_⟩ := hE.2 i S hS
  obtain ⟨Q,hQ⟩ := ground_powerset S
  obtain ⟨e,_,he'⟩ := hw.1.1
  refine ⟨?_,(hfin.powerset hw hQ).of_subset (fun U hU =>
    (hQ _).mpr ((hrow _).mp hU).1),e,(hrow _).mpr
      ⟨fun j hj => (he' j hj).elim,embeds.subset fun j hj => (he' j hj).elim⟩⟩
  intro U hU
  exact (hP _).mpr fun x hx => hsb _ (((hrow _).mp hU).1 x hx)

theorem groundLabelPackets.clip (h : groundLabelPackets w B E g P D)
    (hI : groundSlalom w g I) :
    ∃ y, groundLabelWord w P D y ∧ ∀ z, groundLabelWord w B E z →
      groundSlalomCovers I z → groundSlalomCovers y z := by
  obtain ⟨y,hy,he⟩ := ground_uniformize w (groundLabelPacketClipF 0 1 2 3) ![E,I] (by
    intro i hi
    obtain ⟨S,hS,_⟩ := h.alphabet.1.entry hi
    obtain ⟨V,hV,_⟩ := hI.1.entry hi
    obtain ⟨U,hU,_⟩ := ground_intersection_set S V
    simp only [realize_groundLabelPacketClip]
    exact ⟨U,S,V,hS,hV,hU⟩)
  simp only [realize_groundLabelPacketClip] at he
  change ∀ i U, graphAt y i U → groundLabelPacketClip E I i U at he
  have hmem (i U V : M) (hu : graphAt y i U) (hv : graphAt D i V) : belongs U V := by
    obtain ⟨S,T,hS,hT,hU⟩ := he i U hu
    obtain ⟨_,a,hS',ha,hrow⟩ := h.row i V hv
    obtain rfl := h.alphabet.1.single hS hS'
    exact (hrow _).mpr ⟨fun _ h => ((hU _).mp h).1,
      embeds.of_subset (fun _ h => ((hU _).mp h).2) (hI.2 i T hT _ ha)⟩
  refine ⟨y,⟨hy.bounded_by ?_,hmem⟩,?_⟩
  · intro i U hu
    obtain ⟨V,hv,_⟩ := h.packets.1.entry (hy.domain hu)
    exact (h.packets.2 _ _ hv).1 _ (hmem _ _ _ hu hv)
  · intro z hz hc i a U ha hu
    obtain ⟨S,T,hS,hT,hU⟩ := he i U hu
    exact (hU _).mpr ⟨hz.2 _ _ _ ha hS,hc _ _ _ ha hT⟩

theorem groundLabelPackets.flatten (h : groundLabelPackets w B E g P D)
    {f : M} (hsq : ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ W, groundProduct W b b → embeds W a) (hI : groundSlalom w g I) :
    ∃ J, groundSlalom w f J ∧ ∀ y z, groundLabelWord w P D y →
      groundSlalomCovers I y → groundSlalomCovers y z → groundSlalomCovers J z := by
  obtain ⟨J,hJ,he⟩ := ground_uniformize w
    (exQ (groundLabelPacketClipF 0 1 2 4 ⊓ unionSetF 3 4)) ![D,I] (by
      intro i hi
      obtain ⟨S,hS,_⟩ := h.packets.1.entry hi
      obtain ⟨V,hV,_⟩ := hI.1.entry hi
      obtain ⟨U,hU,_⟩ := ground_intersection_set S V
      obtain ⟨A,hA⟩ := ground_union U
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_groundLabelPacketClip,realize_unionSet]
      exact ⟨A,U,⟨S,V,hS,hV,hU⟩,hA⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_groundLabelPacketClip,realize_unionSet] at he
  change ∀ i A, graphAt J i A → ∃ U, groundLabelPacketClip D I i U ∧ unionSet A U at he
  refine ⟨J,⟨hJ,?_⟩,?_⟩
  · intro i A hA a ha
    obtain ⟨U,⟨S,V,hS,hV,hU⟩,hu⟩ := he i A hA
    obtain ⟨_,b,_,hb,hrow⟩ := h.row _ _ hS
    obtain ⟨W,hW,_⟩ := ground_product b b
    have hUb := embeds.of_subset (show isSubset U V from fun _ h' => ((hU _).mp h').2)
      (hI.2 i V hV b hb)
    obtain ⟨F,hF,hF'⟩ := ground_definable_function U U (sameF 0 1) (default : Fin 0 → M)
      Eq (fun _ _ => realize_same _ _ _ _) (fun x _ => ⟨x,rfl,fun _ h => h.symm⟩)
      (fun _ hx _ h => h ▸ hx)
    apply embeds.trans _ (hsq _ _ _ ha hb W hW)
    apply embeds_indexed_union_product hW hUb (show functionOn F U from ⟨U,hF⟩)
    · intro x hx y hy
      obtain rfl := (hF' x hx y).mp hy
      exact ((hrow _).mp ((hU x).mp hx).1).2
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := (hu x).mp hx
      exact ⟨y,hy,y,(hF' y hy y).mpr rfl,hxy⟩
  · intro y z hy hc hz i a A ha hA
    obtain ⟨U,⟨S,V,hS,hV,hU⟩,hu⟩ := he i A hA
    obtain ⟨Y,_,hY,_⟩ := hy.1.2 i (hJ.domain hA)
    exact (hu _).mpr ⟨Y,(hU _).mpr ⟨hy.2 _ _ _ hY hS,hc _ _ _ hY hV⟩,hz _ _ _ ha hY⟩

end Michael.Internal
