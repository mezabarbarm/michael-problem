module

public import Michael.Forcing.Baire
public import Michael.Forcing.Products
public import Michael.Forcing.CheckedSets

/-! Absoluteness of being a function from omega to omega under complete embeddings. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First
open Michael.Ultra.Laver (graphDigit)

namespace Michael.Forcing

variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

theorem translate_graph_raw (j : CompleteLatticeHom C D) (d : ℕ → ℕ → C) :
    translate j (graph d) = graph (fun i n => j (d i n)) := by
  simp only [graph,translate,natPair,← check_groundOrdered,translate_check]

theorem translate_allPairs (j : CompleteLatticeHom C D) :
    translate j (allPairs C) = allPairs D := by
  rw [allPairs,translate_graph_raw]
  simp only [map_top,allPairs]

theorem translate_digit (j : CompleteLatticeHom C D) (x : BVSet.{0,0} C) (i n : ℕ) :
    graphDigit (translate j x) i n = j (graphDigit x i n) := by
  have h := translate_mem j
    (ordered (check (i : Ordinal.{0}).toPSet) (check (n : Ordinal.{0}).toPSet)) x
  rw [translate_ordered_name,translate_check,translate_check] at h
  exact h

noncomputable def realValue (x : BVSet.{0,0} C) : C :=
  subsetValue x (allPairs C) ⊓ ((⨅ i : ℕ,⨆ n : ℕ,graphDigit x i n) ⊓
    ⨅ i : ℕ,⨅ m : ℕ,⨅ n : ℕ,⨅ _ : m ≠ n,(graphDigit x i m ⊓ graphDigit x i n)ᶜ)

theorem realValue_eq_graphSpace (x : BVSet.{0,0} C) :
    realValue x = (x ∈ᴮ graphSpace C) := by
  apply le_antisymm
  · apply graph_mem_of_function inf_le_left
    · intro i
      exact (inf_le_right.trans inf_le_left).trans (iInf_le _ i)
    · intro i m n hne
      apply disjoint_iff.mp
      apply le_compl_iff_disjoint_right.mp
      exact (inf_le_right.trans inf_le_right).trans
        ((iInf_le _ i).trans ((iInf_le _ m).trans ((iInf_le _ n).trans (iInf_le _ hne))))
  · refine le_inf (graph_subset x) (le_inf (le_iInf fun i => graph_total x i) ?_)
    apply le_iInf
    intro i
    apply le_iInf
    intro m
    apply le_iInf
    intro n
    apply le_iInf
    intro hne
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (graph_unique x i hne))

theorem translate_realValue (j : CompleteLatticeHom C D) (x : BVSet.{0,0} C) :
    realValue (translate j x) = j (realValue x) := by
  unfold realValue
  rw [← translate_allPairs j,translate_subset]
  simp only [translate_digit,map_inf,map_iInf,map_iSup,map_compl']

theorem translated_real_member (j : CompleteLatticeHom C D) (x : BVSet.{0,0} C) :
    (translate j x ∈ᴮ graphSpace D) = j (x ∈ᴮ graphSpace C) := by
  rw [← realValue_eq_graphSpace,translate_realValue,realValue_eq_graphSpace]

/-- Any real that belongs to a translated old set belongs to the
translated old Baire space. The tested real may be an arbitrary later name. -/
theorem real_in_old_set (j : CompleteLatticeHom C D) (X : BVSet.{0,0} C)
    (z : BVSet.{0,0} D) :
    (z ∈ᴮ translate j X) ⊓ (z ∈ᴮ graphSpace D) ≤
      (z ∈ᴮ translate j (graphSpace C)) := by
  cases X with
  | mk I a w =>
    rw [translate,mem_mk,iSup_inf_eq]
    apply iSup_le
    intro i
    have hz : (j (w i) ⊓ (z =ᴮ translate j (a i))) ⊓ (z ∈ᴮ graphSpace D) ≤
        (translate j (a i) ∈ᴮ graphSpace D) :=
      (inf_le_inf inf_le_right le_rfl).trans (mem_congr_left _ _ _)
    rw [translated_real_member,← translate_mem j (a i) (graphSpace C)] at hz
    have he : (j (w i) ⊓ (z =ᴮ translate j (a i))) ⊓ (z ∈ᴮ graphSpace D) ≤
        (translate j (a i) =ᴮ z) := by
      rw [bvEq_symm]
      exact inf_le_left.trans inf_le_right
    exact (le_inf he hz).trans (mem_congr_left _ _ _)

end Michael.Forcing
