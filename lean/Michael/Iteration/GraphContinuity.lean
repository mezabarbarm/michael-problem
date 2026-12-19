module

public import Michael.Iteration.RealContinuity
public import Michael.Forcing.Translate

/-!
# Continuity of the family of translated Baire spaces

At a limit of uncountable cofinality, the Boolean membership of every
name in the Baire space is exactly the join of its memberships in the
translated earlier Baire spaces.
-/

@[expose] public section

open Set BooleanValued BooleanValued.BVSet
open Michael.Forcing Michael.Forcing.Completion
open Michael.First (DigitName graph graphSpace natPair)

namespace Michael.Iteration

variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

theorem translate_graph (j : CompleteLatticeHom C D) (x : DigitName C) :
    translate j (graph x.val) = graph (mapDigits j x).val := by
  simp only [graph,translate,natPair,← check_groundOrdered,translate_check,mapDigits]

theorem mem_translate_graphSpace (j : CompleteLatticeHom C D) (z : BVSet.{0,0} D) :
    (z ∈ᴮ translate j (graphSpace C)) =
      ⨆ x : DigitName C, (z =ᴮ graph (mapDigits j x).val) := by
  simp only [graphSpace,translate,mem_mk,map_top,top_inf_eq,translate_graph]

theorem translate_graphSpace_le (j : CompleteLatticeHom C D) (z : BVSet.{0,0} D) :
    (z ∈ᴮ translate j (graphSpace C)) ≤ (z ∈ᴮ graphSpace D) := by
  rw [mem_translate_graphSpace,graphSpace,mem_mk]
  exact iSup_le fun x => le_iSup_of_le (mapDigits j x) (le_inf le_top le_rfl)

theorem mem_graphSpace_of_dense {P : Type} [Preorder P] {I : Type} {B : I → Type}
    [∀ i, CompleteBooleanAlgebra (B i)]
    (j : ∀ i, CompleteLatticeHom (B i) (Completion P))
    (hl : ∀ x : DigitName (Completion P), ∀ p : P, ∃ q ≤ p, ∃ i, ∃ y : DigitName (B i),
      value q ≤ agreeDigits x (mapDigits (j i) y)) (z : BVSet.{0,0} (Completion P)) :
    (z ∈ᴮ graphSpace (Completion P)) =
      ⨆ i, (z ∈ᴮ translate (j i) (graphSpace (B i))) := by
  apply le_antisymm _ (iSup_le fun i => translate_graphSpace_le (j i) z)
  rw [graphSpace,mem_mk]
  apply iSup_le
  intro x
  rw [top_inf_eq]
  have hd : (⨆ i, (graph x.val ∈ᴮ translate (j i) (graphSpace (B i)))) = ⊤ := by
    apply Completion.eq_top_iff.mpr
    intro p
    apply forces_iSup_iff.mpr
    intro d _
    obtain ⟨q,hq,i,y,he⟩ := hl x d
    refine ⟨q,hq,i,?_⟩
    rw [mem_translate_graphSpace]
    exact le_iSup_of_le y (he.trans (agreeDigits_graph _ _))
  rw [bvEq_symm, ← inf_top_eq (graph x.val =ᴮ z), ← hd, inf_iSup_eq]
  exact iSup_mono fun i => mem_congr_left _ _ _

variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

theorem final_graph_continuity (hcf : CountableBounds ι) (hp : Proper (Condition S))
    (z : BVSet.{0,0} (Completion (Condition S))) :
    (z ∈ᴮ graphSpace (Completion (Condition S))) =
      ⨆ β : ι, (z ∈ᴮ translate (projection S (IsLowerSet.Iio β)).embedding
        (graphSpace (Completion (Stage S (Iio β))))) :=
  mem_graphSpace_of_dense (B := fun β => Completion (Stage S (Iio β)))
    (fun β => (projection S (IsLowerSet.Iio β)).embedding) (local_continuity hcf hp) z

theorem stage_graph_continuity {δ : ι} (hcf : CountableBoundsBelow δ)
    (hp : Proper (Condition S)) (z : BVSet.{0,0} (Completion (Stage S (Iio δ)))) :
    (z ∈ᴮ graphSpace (Completion (Stage S (Iio δ)))) =
      ⨆ β : Iio δ, (z ∈ᴮ translate
        (restriction S (IsLowerSet.Iio β.val) (Iio_subset_Iio β.property.le)).embedding
        (graphSpace (Completion (Stage S (Iio β.val))))) := by
  apply mem_graphSpace_of_dense (B := fun β : Iio δ => Completion (Stage S (Iio β.val)))
    (fun β => (restriction S (IsLowerSet.Iio β.val) (Iio_subset_Iio β.property.le)).embedding)
  intro x p
  obtain ⟨q,hq,β,hβ,y,hy⟩ := stage_continuity hcf hp x p
  exact ⟨q,hq,⟨β,hβ⟩,y,hy⟩

end Michael.Iteration
