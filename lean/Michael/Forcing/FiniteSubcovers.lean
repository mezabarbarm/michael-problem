module

public import Michael.Forcing.CoverNames
public import Michael.Forcing.CheckedSets
public import Michael.Iteration.CH

/-! Finite subcovers, including a witness in every prime quotient. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.Internal

namespace Michael.Forcing

variable {C I : Type} [CompleteBooleanAlgebra C]

theorem coversValue_extensional_family (K : BVSet.{0,0} C) :
    Extensional (coversValue K) := by
  intro F G
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨he,hc⟩ := (accepted_inf J).mp hr
  apply (coversValue_quotient J K G).mp
  rw [← (quotientName_eq J F G).mpr he]
  exact (coversValue_quotient J K F).mpr hc

theorem subsetValue_extensional_right (X : BVSet.{0,0} C) :
    Extensional (fun Y => subsetValue X Y) := by
  intro Y Z
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨he,hs⟩ := (accepted_inf J).mp hr
  apply (subsetValue_quotient J X Z).mp
  rw [← (quotientName_eq J Y Z).mpr he]
  exact (subsetValue_quotient J X Y).mpr hs

theorem family_subset (a : I → BVSet.{0,0} C) (w : I → C) (F : BVSet.{0,0} C)
    (ha : ∀ i,w i ≤ (a i ∈ᴮ F)) : subsetValue (BVSet.mk I a w) F = ⊤ := by
  apply (subsetValue_eq_top_iff _ _).mpr
  intro x
  rw [mem_mk]
  apply iSup_le
  intro i
  rw [bvEq_symm x (a i)]
  exact (le_inf inf_le_right (inf_le_left.trans (ha i))).trans (mem_congr_left _ _ _)

noncomputable def finiteSubcoverValue (K F : BVSet.{0,0} C) : C :=
  ⨆ G : BVSet.{0,0} C,subsetValue G F ⊓ finiteValue G ⊓ coversValue K G

theorem finiteSubcover_extensional (K F : BVSet.{0,0} C) :
    Extensional (fun G => subsetValue G F ⊓ finiteValue G ⊓ coversValue K G) := by
  intro G H
  exact le_inf
    (le_inf
      ((inf_le_inf le_rfl (inf_le_left.trans inf_le_left)).trans (subsetValue_extensional_left F G H))
      ((inf_le_inf le_rfl (inf_le_left.trans inf_le_right)).trans (finiteValue_extensional G H)))
    ((inf_le_inf le_rfl inf_le_right).trans (coversValue_extensional_family K G H))

theorem finiteSubcover_quotient (J : Order.Ideal C) [J.IsPrime] (K F : BVSet.{0,0} C) :
    (∃ G : QuotModel J,isSubset G (quotientName J F) ∧
      finiteSet G (quotientName J BVSet.omega) ∧ covers (quotientName J K) G) ↔
        finiteSubcoverValue K F ∉ J := by
  constructor
  · rintro ⟨G,hsub,hfin,hcov⟩
    obtain ⟨G,rfl⟩ := quotientName_surjective J G
    exact fun h => accepted_meet J
      (accepted_meet J ((subsetValue_quotient J G F).mp hsub) ((finiteValue_quotient J G).mp hfin))
      ((coversValue_quotient J K G).mp hcov)
      (J.lower (le_iSup (fun G : BVSet.{0,0} C =>
        subsetValue G F ⊓ finiteValue G ⊓ coversValue K G) G) h)
  · intro h
    obtain ⟨G,hG⟩ := exists_maximum_of_extensional _ (finiteSubcover_extensional K F)
    change (⨆ G : BVSet.{0,0} C,subsetValue G F ⊓ finiteValue G ⊓ coversValue K G) ∉ J at h
    rw [← hG] at h
    obtain ⟨h,hc⟩ := (accepted_inf J).mp h
    obtain ⟨hs,hf⟩ := (accepted_inf J).mp h
    exact ⟨quotientName J G,(subsetValue_quotient J G F).mpr hs,
      (finiteValue_quotient J G).mpr hf,(coversValue_quotient J K G).mpr hc⟩

end Michael.Forcing
