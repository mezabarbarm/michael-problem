module

public import Michael.Ultra.BooleanFilter
public import Michael.Iteration.CH
import all BooleanValuedAnalysis.SetTheory.ZF.Powerset
import all BooleanValuedAnalysis.SetTheory.ZF.Separation

/-!
# An ultrafilter name on a checked set

A vector assigns one Boolean coefficient to each ground label.
Normalization represents arbitrary potential subsets, including mixed
subsets. Membership of a vector in the ultrafilter name is exactly
the value of the Boolean filter operator.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.Forcing Michael.Internal
open Michael.Forcing.Completion (code code_injective)

namespace Michael.Ultra.BooleanFilter

variable {E C : Type} [CompleteBooleanAlgebra C]

noncomputable def vector (x : E → C) : BVSet.{0,0} C :=
  BVSet.mk E (fun e => check (code e)) x

noncomputable def universeName (E C : Type) [CompleteBooleanAlgebra C] : BVSet.{0,0} C :=
  check (PSet.mk E code)

theorem vector_top : vector (⊤ : E → C) = universeName E C := by
  rw [universeName,check_mk]
  rfl

theorem mem_vector_bot (z : BVSet.{0,0} C) : (z ∈ᴮ vector (⊥ : E → C)) = ⊥ := by
  simp [vector,mem_mk]

theorem eq_code_bot {i j : E} (h : i ≠ j) :
    (check (code i) =ᴮ check (code j) : C) = ⊥ :=
  check_bvEq_bot_of_not_equiv fun he => h (code_injective he)

theorem mem_vector (x : E → C) (i : E) : (check (code i) ∈ᴮ vector x) = x i := by
  rw [vector,mem_mk]
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases h : i = j
    · exact inf_le_left.trans_eq (congrArg x h.symm)
    rw [eq_code_bot h,inf_bot_eq]
    exact bot_le
  · exact le_iSup_of_le i (by rw [bvEq_refl,inf_top_eq])

theorem mem_vector_mono {x y : E → C} (h : x ≤ y) (z : BVSet.{0,0} C) :
    (z ∈ᴮ vector x) ≤ (z ∈ᴮ vector y) := by
  simp only [vector,mem_mk]
  exact iSup_mono fun i => inf_le_inf (h i) le_rfl

theorem vector_subset (x : E → C) : subsetValue (vector x) (universeName E C) = ⊤ := by
  rw [← vector_top,subsetValue_eq_iInf_mem]
  exact top_unique (le_iInf fun z => le_himp_iff.mpr
    (inf_le_right.trans (mem_vector_mono le_top z)))

theorem mem_vector_meet (z : BVSet.{0,0} C) (x y : E → C) :
    (z ∈ᴮ vector (x ⊓ y)) = (z ∈ᴮ vector x) ⊓ (z ∈ᴮ vector y) := by
  apply le_antisymm (le_inf (mem_vector_mono inf_le_left z) (mem_vector_mono inf_le_right z))
  simp only [vector,mem_mk,Pi.inf_apply]
  rw [iSup_inf_eq]
  apply iSup_le
  intro i
  rw [inf_iSup_eq]
  apply iSup_le
  intro j
  by_cases h : i = j
  · subst j
    exact le_iSup_of_le i (by rw [inf_inf_inf_comm,inf_idem])
  · exact (inf_le_inf inf_le_right inf_le_right).trans
      ((bvEq_subst_left _ _ _).trans ((eq_code_bot h).le.trans bot_le))

theorem mem_vector_join (z : BVSet.{0,0} C) (x y : E → C) :
    (z ∈ᴮ vector (x ⊔ y)) = (z ∈ᴮ vector x) ⊔ (z ∈ᴮ vector y) := by
  simp only [vector,mem_mk,Pi.sup_apply,inf_sup_right,iSup_sup_eq]

theorem mem_vector_compl (z : BVSet.{0,0} C) (x : E → C) :
    (z ∈ᴮ vector xᶜ) = (z ∈ᴮ universeName E C) ⊓ (z ∈ᴮ vector x)ᶜ := by
  apply le_antisymm
  · rw [← vector_top]
    refine le_inf (mem_vector_mono le_top z) (le_compl_iff_disjoint_right.mpr ?_)
    rw [disjoint_iff,← mem_vector_meet,compl_inf_eq_bot,mem_vector_bot]
  · rw [← vector_top,← sup_compl_eq_top (x := x),mem_vector_join,inf_sup_right,
      inf_compl_eq_bot,bot_sup_eq]
    exact inf_le_left

noncomputable def sample (E : Type) (z : BVSet.{0,0} C) : E → C :=
  fun i => check (code i) ∈ᴮ z

theorem vector_normalize (z : BVSet.{0,0} C) :
    subsetValue z (universeName E C) ≤ (z =ᴮ vector (sample E z)) := by
  have he : normalizeSubset (universeName E C) z = vector (sample E z) := by
    simp only [universeName,check_mk,normalizeSubset,separate,mk_index,mk_child,mk_weight,
      top_inf_eq,vector]
    rfl
  rw [← he]
  exact subsetValue_le_bvEq_normalizeSubset _ _

variable (U : BooleanFilter E C)

noncomputable def name : BVSet.{0,0} C := BVSet.mk (E → C) vector U.mem

theorem mem_name (x : E → C) : (vector x ∈ᴮ U.name) = U x := by
  rw [name,mem_mk]
  apply le_antisymm
  · apply iSup_le
    intro y
    rw [inf_comm,bvEq_symm]
    apply U.local_mono
    intro e
    have h := mem_congr_right (vector y) (vector x) (check (code e))
    rwa [mem_vector,mem_vector] at h
  · exact le_iSup_of_le x (by rw [bvEq_refl,inf_top_eq])

theorem typed (z : BVSet.{0,0} C) : (z ∈ᴮ U.name) ≤ subsetValue z (universeName E C) := by
  rw [subsetValue_eq_iInf_mem]
  apply le_iInf
  intro t
  rw [le_himp_iff,name,mem_mk,iSup_inf_eq,← vector_top]
  exact iSup_le fun x => (inf_le_inf inf_le_right le_rfl).trans
    ((mem_congr_right z (vector x) t).trans (mem_vector_mono le_top t))

theorem mem_name_iff (z : BVSet.{0,0} C) :
    (z ∈ᴮ U.name) = subsetValue z (universeName E C) ⊓ U (sample E z) := by
  rw [← U.mem_name]
  apply le_antisymm
  · exact le_inf (U.typed z) ((le_inf ((U.typed z).trans (vector_normalize z)) le_rfl).trans
      (mem_congr_left _ _ _))
  · have he := vector_normalize (E := E) z
    rw [bvEq_symm] at he
    exact (inf_le_inf he le_rfl).trans (mem_congr_left _ _ _)

end Michael.Ultra.BooleanFilter
