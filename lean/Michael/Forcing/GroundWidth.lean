module

public import Michael.Forcing.GroundLaver
public import Michael.Forcing.GroundFiniteUnions
public import Michael.Forcing.GroundClosure

/-!
# Square-root widths for internal finite alphabets

The square root is the largest natural b at most a for which the
Cartesian square of b admits an internal injection into a. No external
arithmetic or standardness of the ground naturals is used.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundSquareFit (w a b : M) : Prop :=
  belongs b w ∧ isSubset b a ∧ ∀ W, groundProduct W b b → embeds W a

def groundSquareFitF (w a b : Fin n) : Code n :=
  belongsF b w ⊓ (isSubsetF b a ⊓ allQ (impQ (groundProductF (Fin.last n) b.castSucc b.castSucc)
    (embedsF (Fin.last n) a.castSucc)))

theorem realize_groundSquareFit (w a b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundSquareFitF w a b).Realize env vec ↔ groundSquareFit (vec w) (vec a) (vec b) := by
  simp only [groundSquareFitF, groundSquareFit, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs, realize_isSubset,
    realize_groundProduct, realize_embeds, Fin.snoc_last, Fin.snoc_castSucc]

def groundSquareBound (w a m : M) : Prop :=
  ∀ b, groundSquareFit w a b → isSubset b m

def groundSquareBoundF (w a m : Fin n) : Code n :=
  allQ (impQ (groundSquareFitF w.castSucc a.castSucc (Fin.last n)) (isSubsetF (Fin.last n)
    m.castSucc))

theorem realize_groundSquareBound (w a m : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundSquareBoundF w a m).Realize env vec ↔ groundSquareBound (vec w) (vec a) (vec m) := by
  simp only [groundSquareBoundF, groundSquareBound, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_groundSquareFit, realize_isSubset, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundSquareRoot (w a b : M) : Prop :=
  groundSquareFit w a b ∧ groundSquareBound w a b

def groundSquareRootF (w a b : Fin n) : Code n :=
  groundSquareFitF w a b ⊓ groundSquareBoundF w a b

theorem realize_groundSquareRoot (w a b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundSquareRootF w a b).Realize env vec ↔ groundSquareRoot (vec w) (vec a) (vec b) := by
  simp only [groundSquareRootF, groundSquareRoot, BoundedFormula.realize_inf,
    realize_groundSquareFit, realize_groundSquareBound]

variable [M ⊨ ZFC.theory] {w a b i m f A B D W : M}

theorem groundFinite.product_left (hw : omegaSet w) (hi : belongs i w)
    (hb : groundFinite B w) (hd : groundProduct D i B) : groundFinite D w := by
  let φ : Code 3 := allQ (impQ (groundProductF 3 2 0) (groundFiniteF 3 1))
  have ind := ground_omega_induction hw φ ![B,w]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_groundProduct,realize_groundFinite] at ind
  apply ind _ _ i hi D hd
  · intro i he D hd
    apply groundFinite.empty hw
    intro p hp
    obtain ⟨x,hx,_⟩ := (hd p).mp hp
    exact he x hx
  · intro i _ ih j hs V hv
    obtain ⟨U,hu,_⟩ := ground_product i B
    obtain ⟨T,g,hg,he⟩ := ground_function B (pairCodeF 2 0 1) ![i] (by
      intro y _
      simp only [realize_pairCode]
      obtain ⟨p,hp⟩ := pairCode_exists i y
      exact ⟨p,hp,fun _ h => h.unique hp⟩)
    simp only [realize_pairCode] at he
    apply groundFinite.union hw (ih U hu) (hb.image hg)
    intro p hp
    obtain ⟨x,hx,y,hy,hp⟩ := (hv _).mp hp
    rcases (hs x).mp hx with hx | rfl
    · exact .inl ((hu _).mpr ⟨x,hx,y,hy,hp⟩)
    · exact .inr (hg.1.value hy ((he _ hy _).mpr hp))

theorem groundFinite.product (hw : omegaSet w) (ha : groundFinite A w)
    (hb : groundFinite B w) (hd : groundProduct D A B) : groundFinite D w := by
  obtain ⟨i,hi,hai⟩ := ha
  obtain ⟨V,hv,_⟩ := ground_product i B
  obtain ⟨m,hm,he⟩ := groundFinite.product_left hw hi hb hv
  exact ⟨m,hm,(hd.embeds hv hai (embeds.refl B)).trans he⟩

theorem groundSquareFit.one (hw : omegaSet w) (ha : belongs a w) (hne : ¬ isEmptySet a) :
    ∃ b, groundSquareFit w a b ∧ ¬ isEmptySet b := by
  obtain ⟨e,he,he'⟩ := hw.1.1
  obtain ⟨b,hb,hs⟩ := hw.1.2 e he
  have heq (y : M) (hy : belongs y b) : y = e :=
    ((hs _).mp hy).resolve_left (he' _)
  have hea : belongs e a := by
    rcases ground_ordinal_compare (hw.member_ordinal he) (hw.member_ordinal ha) with h | h | h
    · exact h
    · exact (hne (h ▸ he')).elim
    · exact (he' a h).elim
  refine ⟨b,⟨hb,fun y hy => (heq y hy).symm ▸ hea,?_⟩,fun he => he e ((hs _).mpr (.inr rfl))⟩
  intro W hW
  apply hW.injection a (sameF 0 3) ![e] (fun _ _ z => e = z)
    (fun _ _ _ => realize_same _ _ _ _)
    (fun _ _ _ _ => ⟨e,rfl,fun _ h => h.symm⟩)
    (fun _ _ _ _ _ h => h ▸ hea)
  exact fun _ hx _ hy _ hx' _ hy' _ _ _ =>
    ⟨(heq _ hx).trans (heq _ hx').symm,(heq _ hy).trans (heq _ hy').symm⟩

theorem ground_square_root (hw : omegaSet w) (ha : belongs a w) (hne : ¬ isEmptySet a) :
    ∃ b, groundSquareRoot w a b ∧ ¬ isEmptySet b := by
  obtain ⟨c,hc,hc'⟩ := groundSquareFit.one hw ha hne
  obtain ⟨D,hD⟩ := ground_separate w (groundSquareBoundF 0 1 2) ![w,a]
  simp only [realize_groundSquareBound] at hD
  have had := (hD a).mpr ⟨ha,fun _ h => h.2.1⟩
  obtain ⟨b,hb,hmin⟩ := ground_minimal (show ∃ b, belongs b D from ⟨a,had⟩)
  obtain ⟨hb,hb'⟩ := (hD _).mp hb
  have hne' : ¬ isEmptySet b := fun he => hc' fun y hy => he y (hb' c hc y hy)
  obtain ⟨i,hi,hs⟩ := (hw.zero_or_successor hb).resolve_left hne'
  have hnot : ¬ groundSquareBound w a i :=
    fun h => hmin i ((hs _).mpr (.inr rfl)) ((hD i).mpr ⟨hi,h⟩)
  unfold groundSquareBound at hnot
  push Not at hnot
  obtain ⟨u,hu,hnu⟩ := hnot
  have hiu : belongs i u := by
    rcases ground_ordinal_compare (hw.member_ordinal hi) (hw.member_ordinal hu.1) with h | h | h
    · exact h
    · exact (hnu (h ▸ (show isSubset i i from fun _ h => h))).elim
    · exact (hnu ((hw.member_ordinal hi).1 u h)).elim
  have heq : b = u := by
    apply extensionality
    intro y
    refine ⟨fun hy => ?_,hb' u hu y⟩
    rcases (hs _).mp hy with hy | rfl
    · exact (hw.member_ordinal hu.1).1 i hiu y hy
    · exact hiu
  exact ⟨b,⟨heq.symm ▸ hu,hb'⟩,hne'⟩

/-- Split a width budget into an outer and an inner budget of equal width. -/
theorem groundWidth.sqrt (hw : omegaSet w) (hf : groundWidth w f) :
    ∃ g, groundWidth w g ∧ ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ W, groundProduct W b b → embeds W a := by
  obtain ⟨g,hg,he⟩ := ground_uniformize w
    (exQ (graphAtF 0 2 4 ⊓ (groundSquareRootF 1 4 3 ⊓ notQ (isEmptySetF 3)))) ![f,w] (by
      intro i hi
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_groundSquareRoot,notQ,BoundedFormula.realize_not,realize_isEmptySet]
      obtain ⟨a,ha,hfa,_⟩ := hf.1.2 i hi
      obtain ⟨b,hb,hb'⟩ := ground_square_root hw ha (hf.2.1 _ _ hfa)
      exact ⟨b,a,hfa,hb,hb'⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundSquareRoot,notQ,BoundedFormula.realize_not,realize_isEmptySet] at he
  refine ⟨g,⟨hg.bounded_by ?_,?_,?_⟩,?_⟩
  · intro i b hb
    obtain ⟨_,_,hr,_⟩ := he i b hb
    exact hr.1.1
  · intro i b hb
    obtain ⟨_,_,_,hr⟩ := he i b hb
    exact hr
  · intro c hc
    obtain ⟨W,hW,hu⟩ := ground_product c c
    have hfin := groundFinite.omega_member hc
    obtain ⟨k,hk,hkw⟩ := hfin.product hw hfin hW
    obtain ⟨l,hl,hcl,hkl⟩ := hw.bound_step hc hk
    obtain ⟨N,hN,hn⟩ := hf.2.2 l hl
    refine ⟨N,hN,?_⟩
    intro i b hb hi
    obtain ⟨a,hfa,hr,_⟩ := he i b hb
    have hla := hn i a hfa hi
    apply hr.2 c
    refine ⟨hc,fun z hz => hla _ (hcl z hz),?_⟩
    intro V hv
    obtain rfl := hu V hv
    exact hkw.weaken (fun z hz => hla _ ((hw.member_ordinal hl).1 _ hkl z hz))
  · intro i a b hfa hb
    obtain ⟨a',hfa',hr,_⟩ := he i b hb
    obtain rfl := hf.1.single (hg.domain hb) hfa hfa'
    exact hr.1.2.2

end Michael.Internal
