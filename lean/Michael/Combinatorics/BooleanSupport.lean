module

public import Michael.Combinatorics.BooleanEnvelopes
public import Mathlib.Order.GaloisConnection.Basic

/-! The lower adjoint of a complete Boolean homomorphism, in arbitrary universes. -/

@[expose] public section

namespace Michael.BooleanSupport

variable {D C : Type*} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra C]

noncomputable def project (k : CompleteLatticeHom D C) (r : C) : D :=
  (⨆ d : D, ⨆ _ : r ⊓ k d = ⊥, d)ᶜ

theorem unit (k : CompleteLatticeHom D C) (r : C) : r ≤ k (project k r) := by
  rw [project,map_compl']
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  simp only [map_iSup,inf_iSup_eq]
  apply bot_unique
  exact iSup_le fun d => iSup_le fun hd => hd.le

theorem le_iff (k : CompleteLatticeHom D C) (r : C) (a : D) :
    project k r ≤ a ↔ r ≤ k a := by
  constructor
  · intro h
    exact (unit k r).trans (OrderHomClass.mono k h)
  · intro h
    have hz : r ⊓ k aᶜ = ⊥ := by
      rw [map_compl']
      exact bot_unique ((inf_le_inf h le_rfl).trans_eq inf_compl_eq_bot)
    have hc : aᶜ ≤ ⨆ d : D, ⨆ _ : r ⊓ k d = ⊥, d :=
      le_iSup_of_le aᶜ (le_iSup_of_le hz le_rfl)
    simpa only [project,compl_compl] using compl_le_compl hc

theorem gc (k : CompleteLatticeHom D C) : GaloisConnection (project k) k :=
  le_iff k

theorem mono (k : CompleteLatticeHom D C) : Monotone (project k) :=
  (gc k).monotone_l

theorem map_iSup (k : CompleteLatticeHom D C) {ι : Sort*} (r : ι → C) :
    project k (⨆ i,r i) = ⨆ i,project k (r i) :=
  (gc k).l_iSup

theorem project_bot (k : CompleteLatticeHom D C) : project k ⊥ = ⊥ := by
  apply bot_unique
  exact (le_iff k ⊥ ⊥).mpr bot_le

theorem ne_bot (k : CompleteLatticeHom D C) {r : C} (hr : r ≠ ⊥) :
    project k r ≠ ⊥ := by
  intro h
  have hh := unit k r
  rw [h,map_bot] at hh
  exact hr (bot_unique hh)

theorem compatible (k : CompleteLatticeHom D C) (r : C)
    {d : D} (hd : d ≠ ⊥) (hs : d ≤ project k r) : r ⊓ k d ≠ ⊥ := by
  intro h
  have he : d ≤ ⨆ d' : D, ⨆ _ : r ⊓ k d' = ⊥, d' :=
    le_iSup_of_le d (le_iSup_of_le h le_rfl)
  exact hd (bot_unique ((le_inf he hs).trans_eq inf_compl_eq_bot))

theorem compatible_iff (k : CompleteLatticeHom D C) (r : C) (d : D) :
    r ⊓ k d ≠ ⊥ ↔ project k r ⊓ d ≠ ⊥ := by
  constructor
  · intro h hz
    apply h
    have hp : project k r ≤ dᶜ :=
      le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hz)
    have hr := (le_iff k r dᶜ).mp hp
    rw [map_compl'] at hr
    exact bot_unique ((inf_le_inf hr le_rfl).trans_eq compl_inf_eq_bot)
  · intro h hz
    apply compatible k r h inf_le_left
    apply bot_unique
    exact ((inf_le_inf le_rfl (OrderHomClass.mono k inf_le_right)).trans_eq hz)

end Michael.BooleanSupport
