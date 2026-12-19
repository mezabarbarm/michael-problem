module

public import Michael.Forcing.CardinalPreservation
public import Mathlib.SetTheory.ZFC.Ordinal

/-! Cardinal preservation for arbitrary internal ordinals below a checked cardinal. -/

@[expose] public section

open Cardinal BooleanValued BooleanValued.BVSet
open Michael.Internal

namespace Michael.Forcing

universe u
variable {P C : Type u} [Preorder P] [CompleteBooleanAlgebra C]

theorem surjectionValue_extensional_domain (f Y : BVSet.{u,u} C) :
    Extensional (fun X => surjectionValue f X Y) := by
  intro X Z
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨hXZ,hf⟩ := (accepted_inf J).mp hr
  have he := (quotientName_eq J X Z).mpr hXZ
  apply (surjectionValue_quotient J f Z Y).mp
  rw [← he]
  exact (surjectionValue_quotient J f X Y).mpr hf

theorem proper_chain_surjectionValue_eq_bot {I A : Type u}
    (hp : Proper P) (hc : ChainCondition P (Order.succ ℵ₁))
    (hi : #I < #A) (a : I → PSet.{u}) (b : A → PSet.{u})
    (hb : ∀ i j,PSet.Equiv (b i) (b j) → i = j)
    (f : BVSet.{u,u} (Completion P)) :
    surjectionValue f (check (PSet.mk I a)) (check (PSet.mk A b)) = ⊥ := by
  apply bot_unique
  apply (forces_iff_prime _ _).mpr
  intro J hJ hf
  exact False.elim ((proper_chain_no_internal_surjection hp hc hi a b hb J
    (quotientName J f)) ((surjectionValue_quotient J f _ _).mpr hf))

theorem proper_chain_ordinal_surjectionValue_eq_bot
    (hp : Proper P) (hc : ChainCondition P (Order.succ ℵ₁))
    (κ : Cardinal.{u}) (α : Ordinal.{u}) (hα : α < κ.ord)
    (f : BVSet.{u,u} (Completion P)) :
    surjectionValue f (check α.toPSet) (check κ.ord.toPSet) = ⊥ := by
  conv_lhs => arg 2; rw [Ordinal.toPSet]
  conv_lhs => arg 3; rw [Ordinal.toPSet]
  have hcard : #α.ToType < #κ.ord.ToType := by
    simpa only [mk_toType,Cardinal.card_ord] using (Cardinal.lt_ord.mp hα)
  apply proper_chain_surjectionValue_eq_bot hp hc hcard
    (fun a : α.ToType => (a : Ordinal.{u}).toPSet)
    (fun b : κ.ord.ToType => (b : Ordinal.{u}).toPSet)
  intro i j hij
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  simpa only [Ordinal.rank_toPSet] using PSet.rank_congr hij

theorem proper_chain_internal_ordinal_value
    (hp : Proper P) (hc : ChainCondition P (Order.succ ℵ₁))
    (κ : Cardinal.{u}) (α f : BVSet.{u,u} (Completion P)) :
    (α ∈ᴮ check κ.ord.toPSet) ⊓ surjectionValue f α (check κ.ord.toPSet) = ⊥ := by
  conv_lhs => arg 1; rw [Ordinal.toPSet,check_mk,mem_mk]
  simp only [top_inf_eq,iSup_inf_eq,iSup_eq_bot]
  intro β
  exact bot_unique ((surjectionValue_extensional_domain f (check κ.ord.toPSet) α
    (check (β : Ordinal.{u}).toPSet)).trans_eq
      (proper_chain_ordinal_surjectionValue_eq_bot hp hc κ β β.toOrd.property f))

theorem proper_chain_internal_ordinal_no_surjection
    (hp : Proper P) (hc : ChainCondition P (Order.succ ℵ₁))
    (κ : Cardinal.{u}) (J : Order.Ideal (Completion P)) [J.IsPrime]
    (α f : QuotModel J) (hα : belongs α (ground J κ.ord.toPSet)) :
    ¬ surjectiveGraph f α (ground J κ.ord.toPSet) := by
  obtain ⟨α,rfl⟩ := quotientName_surjective J α
  obtain ⟨f,rfl⟩ := quotientName_surjective J f
  intro hf
  have h := accepted_meet J ((belongs_quotientName J α _).mp hα)
    ((surjectionValue_quotient J f α _).mp hf)
  rw [proper_chain_internal_ordinal_value hp hc κ α f] at h
  exact h J.bot_mem

end Michael.Forcing
