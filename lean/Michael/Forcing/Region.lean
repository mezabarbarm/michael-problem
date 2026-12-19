module

public import Michael.Combinatorics.BooleanSupport

/-!
# Restricting Boolean values to an event

The interval below e is a complete Boolean algebra, with relative
complement. Clipping to e is a surjective complete homomorphism.
-/

@[expose] public section

namespace Michael.Forcing

variable {C : Type*} [CompleteBooleanAlgebra C]

abbrev Region (e : C) := ↥(Set.Iic e)

namespace Region

variable (e : C)

noncomputable instance algebra : CompleteBooleanAlgebra (Region e) where
  toCompleteLattice := inferInstanceAs (CompleteLattice (Set.Iic e))
  le_sup_inf := fun _ _ _ => le_sup_inf
  compl x := ⟨e ⊓ x.valᶜ, inf_le_left⟩
  inf_compl_le_bot x := by
    change x.val ⊓ (e ⊓ x.valᶜ) ≤ ⊥
    rw [inf_left_comm, inf_compl_eq_bot, inf_bot_eq]
  top_le_sup_compl x := by
    change e ≤ x.val ⊔ (e ⊓ x.valᶜ)
    rw [sup_inf_left, sup_compl_eq_top, inf_top_eq]
    exact le_sup_right
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

def cut (x : C) : Region e := ⟨e ⊓ x, inf_le_left⟩

theorem cut_iSup {X : Sort*} (f : X → C) : cut e (⨆ x, f x) = ⨆ x, cut e (f x) := by
  apply Subtype.ext
  rw [Set.Iic.coe_iSup]
  exact inf_iSup_eq _ _

theorem cut_iInf {X : Sort*} (f : X → C) : cut e (⨅ x, f x) = ⨅ x, cut e (f x) := by
  apply Subtype.ext
  rw [Set.Iic.coe_iInf]
  change e ⊓ (⨅ x, f x) = e ⊓ (⨅ x, e ⊓ f x)
  apply le_antisymm
  · exact le_inf inf_le_left (le_iInf fun x => inf_le_inf le_rfl (iInf_le f x))
  · exact inf_le_inf le_rfl (iInf_mono fun _ => inf_le_right)

noncomputable def clip : CompleteLatticeHom C (Region e) where
  toFun := cut e
  map_sSup' s := by rw [sSup_image', sSup_eq_iSup' s, cut_iSup]
  map_sInf' s := by rw [sInf_image', sInf_eq_iInf' s, cut_iInf]

theorem clip_val (x : C) : (clip e x).val = e ⊓ x := rfl

theorem clip_self (x : Region e) : clip e x.val = x :=
  Subtype.ext (inf_eq_right.mpr x.property)

theorem clip_onto : Function.Surjective (clip e) := fun x => ⟨x.val, clip_self e x⟩

theorem clip_mono {b : C} {x : Region e} : x ≤ clip e b ↔ x.val ≤ b :=
  ⟨fun h => (show x.val ≤ e ⊓ b from h).trans inf_le_right, fun h => le_inf x.property h⟩

end Region
end Michael.Forcing
