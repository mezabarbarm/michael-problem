module

public import Michael.Forcing.RealAbsoluteness
import all BooleanValuedAnalysis.SetTheory.ZF.Constructors

/-! Components of tuples belonging to an earlier named set. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First

namespace Michael.Forcing

variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

theorem mem_translate_eq_iSup (j : CompleteLatticeHom C D)
    (z : BVSet.{0,0} D) (X : BVSet.{0,0} C) :
    (z ∈ᴮ translate j X) =
      ⨆ i : X.Index,j (X.weight i) ⊓ (z =ᴮ translate j (X.child i)) := by
  cases X
  rfl

theorem mem_translated_union (j : CompleteLatticeHom C D)
    (z : BVSet.{0,0} D) (X : BVSet.{0,0} C) :
    (z ∈ᴮ translate j (BVSet.union X)) =
      ⨆ i : X.Index,j (X.weight i) ⊓ (z ∈ᴮ translate j (X.child i)) := by
  rw [mem_translate_eq_iSup]
  simp only [BVSet.union,mk_index,mk_weight,mk_child,map_inf,iSup_sigma,
    mem_translate_eq_iSup,inf_iSup_eq,inf_assoc]

theorem member_of_old_member (j : CompleteLatticeHom C D) (X : BVSet.{0,0} C)
    (y z : BVSet.{0,0} D) :
    (y ∈ᴮ translate j X) ⊓ (z ∈ᴮ y) ≤ (z ∈ᴮ translate j (BVSet.union X)) := by
  rw [mem_translate_eq_iSup,mem_translated_union,iSup_inf_eq]
  apply iSup_le
  intro i
  apply le_iSup_of_le i
  exact le_inf (inf_le_left.trans inf_le_left)
    ((inf_le_inf inf_le_right le_rfl).trans (mem_congr_right _ _ _))

theorem pair_mem_ordered (x y : BVSet.{0,0} D) :
    (BVSet.pair x y ∈ᴮ ordered x y) = ⊤ := by
  simp only [ordered,mem_pair,bvEq_refl,sup_top_eq]

theorem ordered_old_components (j : CompleteLatticeHom C D) (X : BVSet.{0,0} C)
    (x y : BVSet.{0,0} D) :
    (ordered x y ∈ᴮ translate j X) ≤
      (x ∈ᴮ translate j (BVSet.union (BVSet.union X))) ⊓
      (y ∈ᴮ translate j (BVSet.union (BVSet.union X))) := by
  have hp : (ordered x y ∈ᴮ translate j X) ≤
      (BVSet.pair x y ∈ᴮ translate j (BVSet.union X)) := by
    have h := member_of_old_member j X (ordered x y) (BVSet.pair x y)
    rwa [pair_mem_ordered,inf_top_eq] at h
  apply hp.trans
  apply le_inf
  · have h := member_of_old_member j (BVSet.union X) (BVSet.pair x y) x
    simpa only [mem_pair,bvEq_refl,top_sup_eq,inf_top_eq] using h
  · have h := member_of_old_member j (BVSet.union X) (BVSet.pair x y) y
    simpa only [mem_pair,bvEq_refl,sup_top_eq,inf_top_eq] using h

theorem old_relation_real_value (j : CompleteLatticeHom C D) (R : BVSet.{0,0} C)
    (x y : BVSet.{0,0} D) :
    (ordered x y ∈ᴮ translate j R) ⊓ (y ∈ᴮ graphSpace D) ≤
      (y ∈ᴮ translate j (graphSpace C)) := by
  exact (inf_le_inf ((ordered_old_components j R x y).trans inf_le_right) le_rfl).trans
    (real_in_old_set j (BVSet.union (BVSet.union R)) y)

theorem old_table_real_values (j : CompleteLatticeHom C D) (R : BVSet.{0,0} C)
    (x α y z : BVSet.{0,0} D) :
    (ordered x (ordered α (ordered y z)) ∈ᴮ translate j R) ⊓
      ((y ∈ᴮ graphSpace D) ⊓ (z ∈ᴮ graphSpace D)) ≤
        (y ∈ᴮ translate j (graphSpace C)) ⊓ (z ∈ᴮ translate j (graphSpace C)) := by
  let R₂ := BVSet.union (BVSet.union R)
  let R₄ := BVSet.union (BVSet.union R₂)
  let R₆ := BVSet.union (BVSet.union R₄)
  have h₁ := (ordered_old_components j R x (ordered α (ordered y z))).trans inf_le_right
  have h₂ := (ordered_old_components j R₂ α (ordered y z)).trans inf_le_right
  have h₃ := ordered_old_components j R₄ y z
  have h : (ordered x (ordered α (ordered y z)) ∈ᴮ translate j R) ≤
      (y ∈ᴮ translate j R₆) ⊓ (z ∈ᴮ translate j R₆) := h₁.trans (h₂.trans h₃)
  apply le_inf
  · exact (inf_le_inf (h.trans inf_le_left) inf_le_left).trans (real_in_old_set j R₆ y)
  · exact (inf_le_inf (h.trans inf_le_right) inf_le_right).trans (real_in_old_set j R₆ z)

end Michael.Forcing
