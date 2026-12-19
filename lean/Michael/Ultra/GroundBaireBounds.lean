module

public import Michael.Model.GroundTags
public import Michael.Forcing.GroundRealRelations
public import Michael.Forcing.GroundFiniteUnions
public import Michael.Forcing.GroundClosure

/-! # Pointwise and eventual bounds for internal families of reals -/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w A f i j : M}

theorem groundFinite.common_at (ha : groundFinite A w) (hw : omegaSet w)
    (hA : ∀ f, belongs f A → functionGraph f w w) (hi : belongs i w) :
    ∃ b, belongs b w ∧ ∀ f, belongs f A → ∀ a, graphAt f i a → belongs a b := by
  obtain ⟨d,hd,he⟩ := ground_definable_function A w (graphAtF 1 0 2) ![i]
    (fun f a => graphAt f i a) (fun _ _ => realize_graphAt _ _ _ _ _)
    (fun f hf => (show functionOn f w from ⟨w,hA f hf⟩).entry hi)
    (fun f hf _ h => (hA f hf).value hi h)
  obtain ⟨b,hb,hu⟩ := ha.values_bounded hw hd
  exact ⟨b,hb,fun f hf a h => hu _ _ hf ((he f hf a).mpr h)⟩

theorem ground_finite_baire_bound (hw : omegaSet w) (ha : groundFinite A w)
    (hA : ∀ f, belongs f A → functionGraph f w w) :
    ∃ b, functionGraph b w w ∧ ∀ f, belongs f A → groundUltraAbove b f := by
  let φ : Code 4 := belongsF 3 0 ⊓ allQ (impQ (belongsF 4 1)
    (allQ (impQ (graphAtF 4 2 5) (belongsF 5 3))))
  have he (i b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,A] i) b) ↔
      belongs b w ∧ ∀ f, belongs f A → ∀ a, graphAt f i a → belongs a b := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    rfl
  obtain ⟨b,hb,h⟩ := ground_uniformize w φ ![w,A] (by
    intro i hi
    simp only [he]
    exact ha.common_at hw hA hi)
  simp only [he] at h
  refine ⟨b,hb.bounded_by (fun _ _ hia => (h _ _ hia).1),?_⟩
  intro f hf i a c hfa hbc
  exact (hw.member_ordinal (h _ _ hbc).1).1 a ((h _ _ hbc).2 f hf a hfa)

theorem ground_countable_baire_bound (hw : omegaSet w) (ha : embeds A w)
    (hA : ∀ f, belongs f A → functionGraph f w w) :
    ∃ b, functionGraph b w w ∧ ∀ f, belongs f A → groundEventuallyLE f b w := by
  obtain ⟨e,he⟩ := ha
  let φ : Code 5 := belongsF 4 0 ⊓ allQ (impQ (belongsF 5 1)
    (allQ (impQ (graphAtF 2 5 6) (impQ (belongsF 6 3)
      (allQ (impQ (graphAtF 5 3 7) (belongsF 7 4)))))))
  have hv (i b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,A,e] i) b) ↔
      belongs b w ∧ ∀ f, belongs f A → ∀ j, graphAt e f j → belongs j i →
        ∀ a, graphAt f i a → belongs a b := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    rfl
  obtain ⟨b,hb,h⟩ := ground_uniformize w φ ![w,A,e] (by
    intro i hi
    simp only [hv]
    obtain ⟨D,hd⟩ := ground_separate A (exQ (graphAtF 0 2 3 ⊓ belongsF 3 1)) ![e,i]
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs] at hd
    have hf : groundFinite D w := by
      refine ⟨i,hi,ground_injection D i (graphAtF 0 1 2) ![e] (graphAt e)
        (fun _ _ => realize_graphAt _ _ _ _ _) ?_ ?_ ?_⟩
      · exact fun f hf => (show functionOn e A from ⟨w,he.1⟩).entry ((hd f).mp hf).1
      · intro f hf j hj
        obtain ⟨hf,j',hj',hji⟩ := (hd f).mp hf
        exact (he.1.single hf hj' hj) ▸ hji
      · exact fun _ _ _ _ _ h1 h2 => he.2 _ _ _ ⟨h1,h2⟩
    obtain ⟨b,hb,hu⟩ := hf.common_at hw (fun f hf => hA f ((hd f).mp hf).1) hi
    exact ⟨b,hb,fun f hf j hj hji => hu f ((hd f).mpr ⟨hf,j,hj,hji⟩)⟩)
  simp only [hv] at h
  refine ⟨b,hb.bounded_by (fun _ _ hia => (h _ _ hia).1),?_⟩
  intro f hf
  obtain ⟨j,hj,hfj,_⟩ := he.1.2 f hf
  obtain ⟨N,hN,hs⟩ := hw.1.2 j hj
  refine ⟨N,hN,fun i hi hin a c hfa hbc => ?_⟩
  have hji : belongs j i := by
    rcases ground_ordinal_compare (hw.member_ordinal hj) (hw.member_ordinal hi) with h|h|h
    · exact h
    · exact (hin ((hs i).mpr (.inr h.symm))).elim
    · exact (hin ((hs i).mpr (.inl h))).elim
  exact (hw.member_ordinal (h _ _ hbc).1).1 a ((h _ _ hbc).2 f hf j hfj hji a hfa)

theorem ground_monotone_envelope (hw : omegaSet w) (hf : functionGraph f w w) :
    ∃ g, groundMonPlus w g ∧ groundUltraAbove g f := by
  let r := fun i b => belongs i b ∧ ∀ j a, isSubset j i → graphAt f j a → belongs a b
  let ψ : Code 3 := belongsF 1 2 ⊓ allQ (allQ
    (impQ (isSubsetF 3 1) (impQ (graphAtF 0 3 4) (belongsF 4 2))))
  have test (i b : M) : ψ.Realize default (Fin.snoc (Fin.snoc ![f] i) b) ↔ r i b := by
    simp only [ψ,r,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_isSubset]
    rfl
  let φ : Code 4 := belongsF 3 1 ⊓ ((belongsF 2 3 ⊓ allQ (allQ
    (impQ (isSubsetF 4 2) (impQ (graphAtF 0 4 5) (belongsF 5 3))))) ⊓
      allQ (impQ (belongsF 4 3) (notQ (belongsF 2 4 ⊓ allQ (allQ
        (impQ (isSubsetF 5 2) (impQ (graphAtF 0 5 6) (belongsF 6 4))))))))
  have hv (i b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![f,w] i) b) ↔
      belongs b w ∧ r i b ∧ ∀ c, belongs c b → ¬ r i c := by
    simp only [φ,r,allQ,impQ,notQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
      realize_isSubset]
    rfl
  obtain ⟨g,hg,h⟩ := ground_uniformize w φ ![f,w] (by
    intro i hi
    simp only [hv]
    obtain ⟨D,hd⟩ := ground_separate w ψ (Fin.snoc ![f] i)
    simp only [test] at hd
    obtain ⟨s,hs,hs'⟩ := hw.1.2 i hi
    obtain ⟨a,ha,hf'⟩ := (groundFinite.omega_member hs).values_bounded_on hw hf (hw.transitive s hs)
    obtain ⟨b,hb,hab,hib⟩ := hw.bound_step ha hi
    have hr : r i b := by
      refine ⟨hib,fun j c hji hjc => hab c (hf' j c ?_ hjc)⟩
      have hj := (show functionOn f w from ⟨w,hf⟩).domain hjc
      exact (hs' j).mpr (((hw.member_ordinal hj).subset_iff_le (hw.member_ordinal hi)).mp hji)
    obtain ⟨c,hc,hmin⟩ := ground_minimal ⟨b,(hd b).mpr ⟨hb,hr⟩⟩
    obtain ⟨hc,hr⟩ := (hd c).mp hc
    exact ⟨c,hc,hr,fun d hd' hrd => hmin d hd' ((hd d).mpr ⟨hw.transitive _ hc d hd',hrd⟩)⟩)
  simp only [hv] at h
  refine ⟨g,⟨hg.bounded_by (fun _ _ hia => (h _ _ hia).1),?_,?_⟩,?_⟩
  · intro i j a b hij hia hjb
    have hi := (hw.member_ordinal (hg.domain hjb)).1 i hij
    obtain ⟨ha,_,hmin⟩ := h _ _ hia
    obtain ⟨hb,hjb',_⟩ := h _ _ hjb
    apply ((hw.member_ordinal ha).subset_iff_le (hw.member_ordinal hb)).mpr
    rcases ground_ordinal_compare (hw.member_ordinal ha) (hw.member_ordinal hb) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (hmin b h ⟨(hw.member_ordinal hb).1 _ hjb'.1 _ hij,
        fun k c hki => hjb'.2 k c (fun z hz => hi z (hki z hz))⟩).elim
  · exact fun i a hia => (hw.member_ordinal (h _ _ hia).1).1 i (h _ _ hia).2.1.1
  · exact fun i a b hia hib => (hw.member_ordinal (h _ _ hib).1).1 a
      ((h _ _ hib).2.1.2 i a (fun _ => id) hia)

end Michael.Internal
