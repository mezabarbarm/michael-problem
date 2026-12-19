module

public import Michael.Forcing.LocalCluster
public import Michael.Forcing.RealNormalization

/-! Prefix cylinders and finite agreement for arbitrary Boolean names of reals. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First Michael.Ultra.Cover
open Michael.Ultra.Laver (graphDigit)

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

abbrev CylinderWord := Σ m : ℕ,Fin m → ℕ

noncomputable def cylinder (x : BVSet.{0,0} C) (s : CylinderWord) : C :=
  ⨅ i : Fin s.1,graphDigit x i.val (s.2 i)

noncomputable def prefixAgree (u v : DigitName C) (m : ℕ) : C :=
  ⨅ i < m,same (u.val i) (v.val i)

theorem cylinder_graph (d : DigitName C) (s : CylinderWord) :
    cylinder (graph d.val) s = ⨅ i : Fin s.1,d.val i.val (s.2 i) := by
  simp only [cylinder,graph_digit]

theorem cylinder_extensional (s : CylinderWord) : Extensional (fun x : BVSet.{0,0} C => cylinder x s) := by
  intro x y
  apply le_iInf
  intro i
  exact (inf_le_inf le_rfl (iInf_le _ i)).trans (mem_congr_right x y _)

theorem prefixAgree_symm (u v : DigitName C) (m : ℕ) :
    prefixAgree u v m = prefixAgree v u m := by
  unfold prefixAgree
  apply iInf_congr
  intro i
  apply iInf_congr
  intro _
  exact same_comm _ _

theorem prefix_cylinder (u v : DigitName C) (m : ℕ) (s : CylinderWord) (hm : s.1 ≤ m) :
    prefixAgree u v m ⊓ cylinder (graph u.val) s ≤ cylinder (graph v.val) s := by
  rw [cylinder_graph,cylinder_graph]
  apply le_iInf
  intro i
  have he : prefixAgree u v m ≤ same (u.val i.val) (v.val i.val) :=
    (iInf_le _ i.val).trans (iInf_le _ (i.isLt.trans_le hm))
  exact (inf_le_inf he (iInf_le _ i)).trans (same_le (u.property i.val) (v.val i.val) (s.2 i))

noncomputable def finiteCylinderCover (s : ℕ → CylinderWord) (w : ℕ → C)
    (N : ℕ) (x : BVSet.{0,0} C) : C := ⨆ n < N,w n ⊓ cylinder x (s n)

theorem finiteCylinderCover_extensional (s : ℕ → CylinderWord) (w : ℕ → C) (N : ℕ) :
    Extensional (finiteCylinderCover s w N) := by
  intro x y
  unfold finiteCylinderCover
  rw [inf_iSup_eq]
  apply iSup_mono
  intro n
  rw [inf_iSup_eq]
  apply iSup_mono
  intro _
  exact le_inf (inf_le_right.trans inf_le_left)
    ((inf_le_inf le_rfl inf_le_right).trans (cylinder_extensional (s n) x y))

end Michael.Forcing
