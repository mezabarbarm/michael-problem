module

public import Michael.Forcing.BasisNames

/-! Arbitrary families of basis-open names have finite internal subcovers. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem basis_finite_subcover (K : BVSet.{0,0} C)
    (hreal : ∀ x,(x ∈ᴮ K) ≤ (x ∈ᴮ graphSpace C))
    (hcompact : ∀ (s : ℕ → CylinderWord) (w : ℕ → C) (r : C),
      (∀ x,r ⊓ (x ∈ᴮ K) ≤ ⨆ n,w n ⊓ cylinder x (s n)) →
      r ≤ ⨆ N,finiteCoverValue K s w N)
    (F : BVSet.{0,0} C) (r : C) (hcov : r ≤ coversValue K F)
    (hopen : ∀ U,r ⊓ (U ∈ᴮ F) ≤ basisOpenValue U) :
    r ≤ finiteSubcoverValue K F := by
  classical
  have : Nonempty CylinderWord := ⟨⟨0,Fin.elim0⟩⟩
  obtain ⟨s,hs⟩ := exists_surjective_nat CylinderWord
  let w : ℕ → C := fun n =>
    ⨆ U : BVSet.{0,0} C,(U ∈ᴮ F) ⊓ subsetValue (cylinderName (s n)) U
  have he (n : ℕ) : Extensional (fun U : BVSet.{0,0} C =>
      (U ∈ᴮ F) ⊓ subsetValue (cylinderName (s n)) U) := by
    intro U V
    exact le_inf ((inf_le_inf le_rfl inf_le_left).trans (mem_congr_left _ _ _))
      ((inf_le_inf le_rfl inf_le_right).trans (subsetValue_extensional_right (cylinderName (s n)) U V))
  choose U hU using fun n => exists_maximum_of_extensional _ (he n)
  have hUF (n : ℕ) : w n ≤ (U n ∈ᴮ F) := (hU n).ge.trans inf_le_left
  have hsub (n : ℕ) : w n ≤ subsetValue (cylinderName (s n)) (U n) :=
    (hU n).ge.trans inf_le_right
  have hc (x : BVSet.{0,0} C) : r ⊓ (x ∈ᴮ K) ≤ ⨆ n,w n ⊓ cylinder x (s n) := by
    have h₁ : r ⊓ (x ∈ᴮ K) ≤ pointCovered F x :=
      (inf_le_inf (hcov.trans (iInf_le _ x)) le_rfl).trans himp_inf_le
    apply (le_inf inf_le_left h₁).trans
    rw [pointCovered,inf_iSup_eq]
    apply iSup_le
    intro V
    have h₂ : r ⊓ ((V ∈ᴮ F) ⊓ (x ∈ᴮ V)) ≤
        ⨆ t : CylinderWord,cylinder x t ⊓ subsetValue (cylinderName t) V :=
      (le_inf ((inf_le_inf le_rfl inf_le_left).trans (hopen V))
        (inf_le_right.trans inf_le_right)).trans (basisOpenValue_local V x)
    apply (le_inf (inf_le_right.trans inf_le_left) h₂).trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro t
    obtain ⟨n,rfl⟩ := hs t
    apply le_iSup_of_le n
    exact le_inf
      (le_iSup_of_le V (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
      (inf_le_right.trans inf_le_left)
  apply (hcompact s w r hc).trans
  apply iSup_le
  intro N
  let G := BVSet.mk (Fin N) (fun i => U i.val) (fun i => w i.val)
  apply le_iSup_of_le G
  have hGF : subsetValue G F = ⊤ := family_subset _ _ F (fun i => hUF i.val)
  have hfin : finiteValue G = ⊤ := finite_family N _ _
  rw [hGF,hfin,inf_top_eq,top_inf_eq]
  exact refined_cover K hreal s w U hsub N

end Michael.Forcing
