module

public import Michael.Ultra.FilterNames

/-!
# Ultrafilter laws in the membership structure

All sets in the statements below are elements of the first-order
model. The proof admits arbitrary names for sets and arbitrary names
for the potential point of a principal ultrafilter.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open Michael.Forcing Michael.Internal
open Michael.Forcing.Completion (code)

namespace Michael.Internal

variable {M : Type*} [language.Structure M]

structure ultrafilterOn (Ω U : M) : Prop where
  typed : ∀ X, belongs X U → isSubset X Ω
  univ : belongs Ω U
  proper : ∀ X, isEmptySet X → ¬ belongs X U
  upward : ∀ X Y, belongs X U → isSubset X Y → isSubset Y Ω → belongs Y U
  intersection : ∀ X Y, belongs X U → belongs Y U →
    ∃ Z, belongs Z U ∧ ∀ t, belongs t Z ↔ belongs t X ∧ belongs t Y
  decide : ∀ X, isSubset X Ω → ∃ Y, (∀ t, belongs t Y ↔ belongs t Ω ∧ ¬ belongs t X) ∧
    (belongs X U ∨ belongs Y U)

def freeOn (Ω U : M) : Prop :=
  ultrafilterOn Ω U ∧ ∀ t X, singletonSet X t → ¬ belongs X U

end Michael.Internal

namespace Michael.Ultra.BooleanFilter

variable {E C : Type} [CompleteBooleanAlgebra C]
  (U : BooleanFilter E C) (J : Order.Ideal C) [hJ : J.IsPrime]

theorem vector_represents {X : QuotModel J}
    (h : isSubset X (quotientName J (universeName E C))) :
    ∃ x : E → C, X = quotientName J (vector x) := by
  obtain ⟨X,rfl⟩ := quotientName_surjective J X
  rw [subsetValue_quotient] at h
  exact ⟨sample E X, (quotientName_eq J _ _).mpr fun hn => h (J.lower (vector_normalize X) hn)⟩

theorem vector_belongs (x : E → C) :
    belongs (quotientName J (vector x)) (quotientName J U.name) ↔ U x ∉ J := by
  rw [belongs_quotientName,U.mem_name]

theorem quotient_typed {X : QuotModel J} (h : belongs X (quotientName J U.name)) :
    isSubset X (quotientName J (universeName E C)) := by
  obtain ⟨X,rfl⟩ := quotientName_surjective J X
  rw [subsetValue_quotient]
  exact fun hn => (belongs_quotientName J _ _).mp h (J.lower (U.typed X) hn)

theorem quotient_intersection (x y : E → C) (t : QuotModel J) :
    belongs t (quotientName J (vector (x ⊓ y))) ↔
      belongs t (quotientName J (vector x)) ∧ belongs t (quotientName J (vector y)) := by
  obtain ⟨t,rfl⟩ := quotientName_surjective J t
  simp only [belongs_quotientName,mem_vector_meet,accepted_inf]

theorem accepts_compl {r : C} : rᶜ ∉ J ↔ ¬ r ∉ J := by
  constructor
  · intro h h'
    exact accepted_meet J h' h (inf_compl_eq_bot (a := r) ▸ J.bot_mem)
  · intro h h'
    exact hJ.toIsProper.top_notMem
      ((sup_compl_eq_top (x := r)) ▸ Order.Ideal.sup_mem (not_not.mp h) h')

theorem quotient_complement (x : E → C) (t : QuotModel J) :
    belongs t (quotientName J (vector xᶜ)) ↔
      belongs t (quotientName J (universeName E C)) ∧ ¬ belongs t (quotientName J (vector x)) := by
  obtain ⟨t,rfl⟩ := quotientName_surjective J t
  simp only [belongs_quotientName,mem_vector_compl,accepted_inf,accepts_compl]

theorem quotient : ultrafilterOn (quotientName J (universeName E C)) (quotientName J U.name) where
  typed _ h := U.quotient_typed J h
  univ := by
    rw [← vector_top,U.vector_belongs,U.top]
    exact hJ.toIsProper.top_notMem
  proper X h := by
    have he : X = quotientName J (vector (⊥ : E → C)) := by
      apply Internal.extensionality
      intro t
      obtain ⟨t,rfl⟩ := quotientName_surjective J t
      rw [belongs_quotientName,mem_vector_bot]
      exact iff_of_false (h _) (fun hn => hn J.bot_mem)
    rw [he,U.vector_belongs,U.bot]
    exact not_not.mpr J.bot_mem
  upward X Y hx hxy hy := by
    obtain ⟨X,rfl⟩ := quotientName_surjective J X
    obtain ⟨Y,rfl⟩ := quotientName_surjective J Y
    rw [belongs_quotientName,U.mem_name_iff,accepted_inf] at hx ⊢
    rw [subsetValue_quotient] at hxy hy
    have h : subsetValue X Y ⊓ U (sample E X) ≤ U (sample E Y) := by
      apply U.local_mono
      intro e
      rw [subsetValue_eq_iInf_mem]
      exact le_himp_iff.mp (iInf_le _ (check (code e)))
    exact ⟨hy,fun hn => accepted_meet J hxy hx.2 (J.lower h hn)⟩
  intersection X Y hx hy := by
    obtain ⟨x,rfl⟩ := vector_represents J (U.quotient_typed J hx)
    obtain ⟨y,rfl⟩ := vector_represents J (U.quotient_typed J hy)
    refine ⟨_,?_,quotient_intersection J x y⟩
    rw [U.vector_belongs,U.meet]
    exact accepted_meet J ((U.vector_belongs J x).mp hx) ((U.vector_belongs J y).mp hy)
  decide X hx := by
    obtain ⟨x,rfl⟩ := vector_represents J hx
    refine ⟨_,quotient_complement J x,?_⟩
    rw [U.vector_belongs,U.vector_belongs,U.compl,accepts_compl]
    exact Classical.em _

noncomputable def point (i : E) : E → C := by
  classical
  exact fun j => if i = j then ⊤ else ⊥

theorem mem_le_join (x : E → C) : U x ≤ ⨆ i,x i :=
  (U.mono (show x ≤ fun _ : E => ⨆ i, x i from fun i => le_iSup _ i)).trans_eq (U.const _)

theorem mixed_point (h : ∀ i, U (point i) = ⊥) (y : BVSet.{0,0} C) :
    U (sample E (BVSet.pair y y)) = ⊥ := by
  classical
  let x := sample E (BVSet.pair y y)
  have hx (i : E) : x i = (y =ᴮ check (code i)) := by
    simp only [x,sample,mem_pair,sup_idem,bvEq_symm (check (code i)) y]
  change U x = ⊥
  apply bot_unique
  apply (le_inf (U.mem_le_join x) le_rfl).trans
  rw [iSup_inf_eq]
  apply iSup_le
  intro i
  apply le_trans _ (h i).le
  apply U.local_mono
  intro j
  by_cases hij : i = j
  · rw [point,ite_eq_left hij]
    exact le_top
  · rw [point,ite_eq_right hij,hx,hx]
    exact (bvEq_subst_left _ _ _).trans_eq (eq_code_bot hij)

theorem quotient_free (h : ∀ i, U (point i) = ⊥) :
    freeOn (quotientName J (universeName E C)) (quotientName J U.name) := by
  refine ⟨U.quotient J,?_⟩
  intro t X hx
  obtain ⟨t,rfl⟩ := quotientName_surjective J t
  have he : X = quotientName J (BVSet.pair t t) := Internal.extensionality fun z =>
    ((singleton_iff.mp hx) z).trans ((doubleton_quotient J t t) z).symm
  rw [he,belongs_quotientName,U.mem_name_iff,U.mixed_point h,inf_bot_eq]
  exact not_not.mpr J.bot_mem

end Michael.Ultra.BooleanFilter
