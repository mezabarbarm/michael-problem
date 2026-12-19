module

public import Michael.Forcing.OldMembers

/-! Unions of a given family of names and their complete translations. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet

namespace Michael.Forcing

variable {C D I : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

def familyUnion (x : I → BVSet.{0,0} C) : BVSet.{0,0} C :=
  BVSet.union (BVSet.mk I x (fun _ => ⊤))

theorem mem_familyUnion (x : I → BVSet.{0,0} C) (z : BVSet.{0,0} C) :
    (z ∈ᴮ familyUnion x) = ⨆ i,(z ∈ᴮ x i) := by
  simp only [familyUnion,mem_union,boundedExists,mk_index,mk_child,mk_weight,top_inf_eq]

theorem mem_translate_familyUnion (j : CompleteLatticeHom C D)
    (x : I → BVSet.{0,0} C) (z : BVSet.{0,0} D) :
    (z ∈ᴮ translate j (familyUnion x)) = ⨆ i,(z ∈ᴮ translate j (x i)) := by
  simp only [familyUnion,mem_translated_union,mk_index,mk_child,mk_weight,map_top,top_inf_eq]

theorem bvEq_top_of_mem_eq (X Y : BVSet.{0,0} C)
    (h : ∀ z,(z ∈ᴮ X) = (z ∈ᴮ Y)) : (X =ᴮ Y) = ⊤ := by
  rw [bvEq_eq_iInf_mem_iff]
  simp only [h,himp_self,inf_top_eq,iInf_top]

theorem mem_eq_of_bvEq_top {X Y : BVSet.{0,0} C} (h : (X =ᴮ Y) = ⊤)
    (z : BVSet.{0,0} C) : (z ∈ᴮ X) = (z ∈ᴮ Y) := by
  apply le_antisymm
  · have he := mem_congr_right X Y z
    simpa only [h,top_inf_eq] using he
  · have he := mem_congr_right Y X z
    simpa only [bvEq_symm Y X,h,top_inf_eq] using he

theorem lift_membership_union (j : CompleteLatticeHom C D)
    (X : BVSet.{0,0} C) (x : I → BVSet.{0,0} C)
    (h : ∀ z,(z ∈ᴮ X) = ⨆ i,(z ∈ᴮ x i)) (z : BVSet.{0,0} D) :
    (z ∈ᴮ translate j X) = ⨆ i,(z ∈ᴮ translate j (x i)) := by
  have he : (X =ᴮ familyUnion x) = ⊤ :=
    bvEq_top_of_mem_eq X _ (fun z => by rw [mem_familyUnion]; exact h z)
  have het : (translate j X =ᴮ translate j (familyUnion x)) = ⊤ := by
    rw [translate_eq,he,map_top]
  rw [mem_eq_of_bvEq_top het z,mem_translate_familyUnion]

end Michael.Forcing
