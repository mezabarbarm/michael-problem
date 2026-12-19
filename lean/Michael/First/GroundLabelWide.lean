module

public import Michael.First.GroundLabelDiagonal

/-!
# Unbounded pairs and their finite blocks

A point is retained if every block it realizes has unbounded first
projection. Removing the other blocks preserves unboundedness.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelBlock (w b k : M) : Prop :=
  ∃ s t, pairCode b s t ∧ functionGraph s k w ∧ functionGraph t k w

def groundLabelBlockF (w b k : Fin n) : Code n :=
  exQ (exQ (pairCodeF b.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓ (functionGraphF
    (Fin.last n).castSucc k.castSucc.castSucc w.castSucc.castSucc ⊓ functionGraphF (Fin.last
    (n+1)) k.castSucc.castSucc w.castSucc.castSucc)))

theorem realize_groundLabelBlock (w b k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelBlockF w b k).Realize env vec ↔ groundLabelBlock (vec w) (vec b) (vec k) := by
  simp only [groundLabelBlockF, groundLabelBlock, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_functionGraph, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelBlocks (w T : M) : Prop :=
  ∀ b, belongs b T ↔ ∃ k, belongs k w ∧ groundLabelBlock w b k

def groundLabelBlocksF (w T : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) T.castSucc) (exQ (belongsF (Fin.last (n+1))
    w.castSucc.castSucc ⊓ groundLabelBlockF w.castSucc.castSucc (Fin.last n).castSucc (Fin.last
    (n+1)))))

theorem realize_groundLabelBlocks (w T : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelBlocksF w T).Realize env vec ↔ groundLabelBlocks (vec w) (vec T) := by
  simp only [groundLabelBlocksF, groundLabelBlocks, allQ, iffQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_groundLabelBlock, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelCell (b x z : M) : Prop :=
  ∃ s t, pairCode b s t ∧ isSubset s x ∧ isSubset t z

def groundLabelCellF (b x z : Fin n) : Code n :=
  exQ (exQ (pairCodeF b.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓ (isSubsetF
    (Fin.last n).castSucc x.castSucc.castSucc ⊓ isSubsetF (Fin.last (n+1)) z.castSucc.castSucc)))

theorem realize_groundLabelCell (b x z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelCellF b x z).Realize env vec ↔ groundLabelCell (vec b) (vec x) (vec z) := by
  simp only [groundLabelCellF, groundLabelCell, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_isSubset, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelWidens (X R p b x z : M) : Prop :=
  belongs x X ∧ belongs z X ∧ atomLookup R p x z ∧ groundLabelCell b x z

def groundLabelWidensF (X R p b x z : Fin n) : Code n :=
  belongsF x X ⊓ (belongsF z X ⊓ (atomLookupF R p x z ⊓ groundLabelCellF b x z))

theorem realize_groundLabelWidens (X R p b x z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelWidensF X R p b x z).Realize env vec ↔ groundLabelWidens (vec X) (vec R) (vec p)
      (vec b) (vec x) (vec z) := by
  simp only [groundLabelWidensF, groundLabelWidens, BoundedFormula.realize_inf, realize_belongs,
    realize_atomLookup, realize_groundLabelCell]

def groundLabelWide (w X R p b : M) : Prop :=
  ∀ f, belongs f X → ∃ x z, groundLabelWidens X R p b x z ∧ groundLabelEscapes x f w

def groundLabelWideF (w X R p b : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) X.castSucc) (exQ (exQ (groundLabelWidensF (l3 X) (l3 R) (l3 p)
    (l3 b) (Fin.last (n+1)).castSucc (Fin.last (n+2)) ⊓ groundLabelEscapesF (Fin.last
    (n+1)).castSucc (Fin.last n).castSucc.castSucc (l3 w)))))

theorem realize_groundLabelWide (w X R p b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelWideF w X R p b).Realize env vec ↔ groundLabelWide (vec w) (vec X) (vec R) (vec p)
      (vec b) := by
  simp only [groundLabelWideF, groundLabelWide, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_groundLabelWidens, realize_groundLabelEscapes, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelCatch (w X R p b f : M) : Prop :=
  belongs f X ∧ (¬ groundLabelWide w X R p b → ∀ x z, groundLabelWidens X R p b x z → ¬
    groundLabelEscapes x f w)

def groundLabelCatchF (w X R p b f : Fin n) : Code n :=
  belongsF f X ⊓ impQ (notQ (groundLabelWideF w X R p b)) (allQ (allQ (impQ (groundLabelWidensF
    X.castSucc.castSucc R.castSucc.castSucc p.castSucc.castSucc b.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1))) (notQ (groundLabelEscapesF (Fin.last n).castSucc
    f.castSucc.castSucc w.castSucc.castSucc)))))

theorem realize_groundLabelCatch (w X R p b f : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelCatchF w X R p b f).Realize env vec ↔ groundLabelCatch (vec w) (vec X) (vec R)
      (vec p) (vec b) (vec f) := by
  simp only [groundLabelCatchF, groundLabelCatch, impQ, notQ, allQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_all,
    realize_belongs, realize_groundLabelWide, realize_groundLabelWidens,
    realize_groundLabelEscapes, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelCore (w X R p T b x z : M) : Prop :=
  groundLabelWidens X R p b x z ∧ ∀ c, belongs c T → groundLabelCell c x z → groundLabelWide w X R
    p c

def groundLabelCoreF (w X R p T b x z : Fin n) : Code n :=
  groundLabelWidensF X R p b x z ⊓ allQ (impQ (belongsF (Fin.last n) T.castSucc) (impQ
    (groundLabelCellF (Fin.last n) x.castSucc z.castSucc) (groundLabelWideF w.castSucc X.castSucc
    R.castSucc p.castSucc (Fin.last n))))

theorem realize_groundLabelCore (w X R p T b x z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelCoreF w X R p T b x z).Realize env vec ↔ groundLabelCore (vec w) (vec X) (vec R)
      (vec p) (vec T) (vec b) (vec x) (vec z) := by
  simp only [groundLabelCoreF, groundLabelCore, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_groundLabelWidens,
    realize_belongs, realize_groundLabelCell, realize_groundLabelWide, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelCeil (w X R p T b m k j : M) : Prop :=
  belongs j w ∧ (isSubset m k → ∀ x z, groundLabelCore w X R p T b x z → ∀ a, graphAt x k a → ¬
    belongs j a)

def groundLabelCeilF (w X R p T b m k j : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  belongsF j w ⊓ impQ (isSubsetF m k) (allQ (allQ (impQ (groundLabelCoreF w.castSucc.castSucc
    X.castSucc.castSucc R.castSucc.castSucc p.castSucc.castSucc T.castSucc.castSucc
    b.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (allQ (impQ (graphAtF (Fin.last
    n).castSucc.castSucc (l3 k) (Fin.last (n+2))) (notQ (belongsF (l3 j) (Fin.last (n+2)))))))))

theorem realize_groundLabelCeil (w X R p T b m k j : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelCeilF w X R p T b m k j).Realize env vec ↔ groundLabelCeil (vec w) (vec X) (vec R)
      (vec p) (vec T) (vec b) (vec m) (vec k) (vec j) := by
  simp only [groundLabelCeilF, groundLabelCeil, impQ, allQ, notQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_not,
    realize_belongs, realize_isSubset, realize_groundLabelCore, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X A d R p T b s t k m x z : M}

theorem ground_label_blocks (hw : omegaSet w) : ∃ T, groundLabelBlocks w T := by
  obtain ⟨L,hL,_⟩ := ground_sequences w hw
  obtain ⟨V,hV,_⟩ := ground_product L L
  obtain ⟨T,hT⟩ := ground_separate V
    (exQ (belongsF 2 0 ⊓ groundLabelBlockF 0 1 2)) ![w]
  refine ⟨T,fun b => ?_⟩
  simp only [hT,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
    realize_groundLabelBlock]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨k,hk,s,t,hb,hs,ht⟩ := h
  exact (hV _).mpr ⟨s,(hL _).mpr ⟨k,hk,hs⟩,t,(hL _).mpr ⟨k,hk,ht⟩,hb⟩

theorem groundLabelBlocks.countable (hw : omegaSet w) (hT : groundLabelBlocks w T) :
    embeds T w := by
  obtain ⟨L,hL,_⟩ := ground_sequences w hw
  obtain ⟨V,hV,_⟩ := ground_product L L
  obtain ⟨W,hW,_⟩ := ground_product w w
  have hL' := hL.countable hw (embeds.refl w)
  apply embeds.of_subset _ ((hV.embeds hW hL' hL').trans
    (embeds_pairs_omega hw (fun p hp => (hW p).mp hp)))
  intro b hb
  obtain ⟨k,hk,s,t,hb,hs,ht⟩ := (hT _).mp hb
  exact (hV _).mpr ⟨s,(hL _).mpr ⟨k,hk,hs⟩,t,(hL _).mpr ⟨k,hk,ht⟩,hb⟩

theorem groundLabelBlocks.root (hw : omegaSet w) (hT : groundLabelBlocks w T) :
    ∃ b, belongs b T ∧ ∀ x z, groundLabelCell b x z := by
  obtain ⟨e,hew,he⟩ := hw.1.1
  obtain ⟨b,hb⟩ := pairCode_exists e e
  have he' : functionGraph e e w :=
    ⟨fun a ha => (he a ha).elim,fun a ha => (he a ha).elim⟩
  exact ⟨b,(hT b).mpr ⟨e,hew,e,e,hb,he',he'⟩,
    fun _ _ => ⟨e,e,hb,fun i hi => (he i hi).elim,fun i hi => (he i hi).elim⟩⟩

theorem groundLabelWide.core (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (hb : belongs b T) (h : groundLabelWide w X R p b)
    {f : M} (hf : belongs f X) :
    ∃ x z, groundLabelCore w X R p T b x z ∧ groundLabelEscapes x f w := by
  obtain ⟨F,hF,he⟩ := ground_uniformize T
    (groundLabelCatchF 0 1 2 3 4 5) ![w,X,R,p] (by
      intro c _
      simp only [realize_groundLabelCatch]
      by_cases hc : groundLabelWide w X R p c
      · exact ⟨f,hf,fun hn => (hn hc).elim⟩
      unfold groundLabelWide at hc
      push Not at hc
      obtain ⟨g,hg,hg'⟩ := hc
      exact ⟨g,hg,fun _ => hg'⟩)
  simp only [realize_groundLabelCatch] at he
  have hF' : functionGraph F T X := hF.bounded_by fun _ _ h => (he _ _ h).1
  obtain ⟨g,hg,hdom⟩ := ground_label_diagonal hw hX (hT.countable hw) hb hF' hf
  obtain ⟨x,z,hx,hesc⟩ := h g hg
  obtain ⟨hxf,hall⟩ := hdom x hesc
  refine ⟨x,z,⟨hx,?_⟩,hxf⟩
  intro c hc hcell
  obtain ⟨u,hu,_⟩ := hF.entry hc
  by_contra hn
  exact (he _ _ hu).2 hn x z ⟨hx.1,hx.2.1,hx.2.2.1,hcell⟩ (hall _ _ hu)

theorem groundLabelWide.split (hw : omegaSet w) (hX : groundFunctions X w w)
    (hT : groundLabelBlocks w T) (hb : belongs b T) (h : groundLabelWide w X R p b)
    (hm : belongs m w) :
    ∃ k, belongs k w ∧ isSubset m k ∧ ∀ j, belongs j w → ∃ x z a,
      groundLabelCore w X R p T b x z ∧ graphAt x k a ∧ belongs j a := by
  by_contra hn
  obtain ⟨f,hf,he⟩ := ground_uniformize w
    (groundLabelCeilF 0 1 2 3 4 5 6 7 8) ![w,X,R,p,T,b,m] (by
      intro k hk
      simp only [realize_groundLabelCeil]
      by_cases hmk : isSubset m k
      · by_contra hbad
        apply hn
        refine ⟨k,hk,hmk,?_⟩
        intro j hj
        by_contra h'
        exact hbad ⟨j,hj,fun _ x z hc a ha hja => h' ⟨x,z,a,hc,ha,hja⟩⟩
      · exact ⟨m,hm,fun h' => (hmk h').elim⟩)
  simp only [realize_groundLabelCeil] at he
  have hf' : functionGraph f w w := hf.bounded_by fun _ _ h => (he _ _ h).1
  obtain ⟨x,z,hc,hesc⟩ := h.core hw hX hT hb ((hX _).mpr hf')
  obtain ⟨k,hk,hmk,hbad⟩ := hesc m hm
  apply hbad
  intro a j ha hj
  have haw := ((hX _).mp hc.1.1).value hk ha
  have hjw := hf'.value hk hj
  rcases ground_ordinal_compare (hw.member_ordinal haw) (hw.member_ordinal hjw)
      with hlt | rfl | hgt
  · exact (hw.member_ordinal hjw).1 _ hlt
  · exact fun _ h => h
  · exact ((he _ _ hj).2 hmk _ _ hc _ ha hgt).elim

end Michael.Internal
