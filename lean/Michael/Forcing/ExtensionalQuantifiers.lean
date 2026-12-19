module

public import Michael.Forcing.RealNormalization

/-! Quantifier laws for extensional predicates in a full Boolean name universe. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem extensional_meet {φ ψ : BVSet.{0,0} C → C} (hφ : Extensional φ) (hψ : Extensional ψ) :
    Extensional (fun x => φ x ⊓ ψ x) := by
  intro x y
  exact le_inf ((inf_le_inf le_rfl inf_le_left).trans (hφ x y))
    ((inf_le_inf le_rfl inf_le_right).trans (hψ x y))

theorem extensional_join {φ ψ : BVSet.{0,0} C → C} (hφ : Extensional φ) (hψ : Extensional ψ) :
    Extensional (fun x => φ x ⊔ ψ x) := by
  intro x y
  rw [inf_sup_left]
  exact sup_le_sup (hφ x y) (hψ x y)

theorem extensional_imp {φ ψ : BVSet.{0,0} C → C} (hφ : Extensional φ) (hψ : Extensional ψ) :
    Extensional (fun x => φ x ⇨ ψ x) := by
  simpa only [himp_eq] using extensional_join hψ (extensional_compl hφ)

theorem extensional_sup {I : Sort*} {φ : I → BVSet.{0,0} C → C}
    (hφ : ∀ i,Extensional (φ i)) : Extensional (fun x => ⨆ i,φ i x) := by
  intro x y
  rw [inf_iSup_eq]
  exact iSup_mono fun i => hφ i x y

theorem extensional_inf {I : Sort*} {φ : I → BVSet.{0,0} C → C}
    (hφ : ∀ i,Extensional (φ i)) : Extensional (fun x => ⨅ i,φ i x) := by
  intro x y
  exact le_iInf fun i => (inf_le_inf le_rfl (iInf_le _ i)).trans (hφ i x y)

theorem accepted_exists_extensional (J : Order.Ideal C) [J.IsPrime]
    {φ : BVSet.{0,0} C → C} (hφ : Extensional φ) :
    (⨆ x,φ x) ∉ J ↔ ∃ x,φ x ∉ J := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_maximum_of_extensional _ hφ
    exact ⟨x,fun hn => h (hx ▸ hn)⟩
  · rintro ⟨x,hx⟩ h
    exact hx (J.lower (le_iSup φ x) h)

theorem accepted_forall_extensional (J : Order.Ideal C) [J.IsPrime]
    {φ : BVSet.{0,0} C → C} (hφ : Extensional φ) :
    (⨅ x,φ x) ∉ J ↔ ∀ x,φ x ∉ J := by
  constructor
  · intro h x hx
    exact h (J.lower (iInf_le φ x) hx)
  · intro h hn
    have hc : (⨅ x,φ x)ᶜ ∉ J := by
      intro hc
      have ht := Order.Ideal.sup_mem hn hc
      rw [sup_compl_eq_top] at ht
      exact (inferInstance : J.IsPrime).toIsProper.top_notMem ht
    rw [compl_iInf] at hc
    obtain ⟨x,hx⟩ := (accepted_exists_extensional J (extensional_compl hφ)).mp hc
    have hb := accepted_meet J (h x) hx
    rw [inf_compl_eq_bot] at hb
    exact hb J.bot_mem

end Michael.Forcing
