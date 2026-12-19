module

public import Michael.Forcing.FiniteSubcovers
public import Michael.Forcing.PrefixCompact

/-! Names of cylinders and of open sets given by the prefix basis. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def cylinderName (s : CylinderWord) : BVSet.{0,0} C :=
  separate (graphSpace C) (fun x => cylinder x s)

theorem mem_cylinderName (x : BVSet.{0,0} C) (s : CylinderWord) :
    (x ∈ᴮ cylinderName s) = (x ∈ᴮ graphSpace C) ⊓ cylinder x s :=
  mem_separate _ _ (cylinder_extensional s)

noncomputable def basisOpenValue (U : BVSet.{0,0} C) : C :=
  subsetValue U (graphSpace C) ⊓
    ⨅ x : BVSet.{0,0} C,(x ∈ᴮ U) ⇨
      ⨆ s : CylinderWord,cylinder x s ⊓ subsetValue (cylinderName s) U

theorem subsetValue_apply (X Y x : BVSet.{0,0} C) :
    subsetValue X Y ⊓ (x ∈ᴮ X) ≤ (x ∈ᴮ Y) := by
  rw [subsetValue_eq_iInf_mem]
  exact (inf_le_inf (iInf_le _ x) le_rfl).trans himp_inf_le

theorem basisOpenValue_local (U x : BVSet.{0,0} C) :
    basisOpenValue U ⊓ (x ∈ᴮ U) ≤
      ⨆ s : CylinderWord,cylinder x s ⊓ subsetValue (cylinderName s) U :=
  (inf_le_inf (inf_le_right.trans (iInf_le _ x)) le_rfl).trans himp_inf_le

theorem refined_cover (K : BVSet.{0,0} C)
    (hK : ∀ x,(x ∈ᴮ K) ≤ (x ∈ᴮ graphSpace C))
    (s : ℕ → CylinderWord) (w : ℕ → C) (U : ℕ → BVSet.{0,0} C)
    (hU : ∀ n,w n ≤ subsetValue (cylinderName (s n)) (U n)) (N : ℕ) :
    finiteCoverValue K s w N ≤
      coversValue K (BVSet.mk (Fin N) (fun i => U i.val) (fun i => w i.val)) := by
  apply le_iInf
  intro x
  rw [le_himp_iff]
  have hcov : finiteCoverValue K s w N ⊓ (x ∈ᴮ K) ≤ finiteCylinderCover s w N x :=
    (inf_le_inf (iInf_le _ x) le_rfl).trans himp_inf_le
  apply (le_inf inf_le_right hcov).trans
  rw [finiteCylinderCover,inf_iSup_eq]
  apply iSup_le
  intro n
  rw [inf_iSup_eq]
  apply iSup_le
  intro hn
  apply le_iSup_of_le (U n)
  apply le_inf
  · exact (inf_le_right.trans inf_le_left).trans
      (weight_le_mem_child (BVSet.mk (Fin N) (fun i => U i.val) (fun i => w i.val)) ⟨n,hn⟩)
  · apply le_trans (b := subsetValue (cylinderName (s n)) (U n) ⊓ (x ∈ᴮ cylinderName (s n))) _
      (subsetValue_apply _ _ x)
    rw [mem_cylinderName]
    exact le_inf ((inf_le_right.trans inf_le_left).trans (hU n))
      (le_inf (inf_le_left.trans (hK x)) (inf_le_right.trans inf_le_right))

end Michael.Forcing
