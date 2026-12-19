module

public import Michael.Forcing.FunctionNames
public import Michael.Forcing.FiniteDecisions
public import Michael.Iteration.Masters

/-! Properness and chain conditions applied to arbitrary internal function graphs. -/

@[expose] public section

open Set Cardinal BooleanValued BooleanValued.BVSet

namespace Michael.Forcing

open Completion Michael.Internal

universe u

variable {P I A : Type u} [Preorder P]

theorem Proper.no_countable_collapse [Countable I] [Uncountable A]
    (h : Proper P) (r : Completion P) (hr : r ≠ ⊥)
    (f : I → A → Completion P) (ht : ∀ i,r ≤ ⨆ a,f i a)
    (hd : ∀ i a b,a ≠ b → r ⊓ f i a ⊓ f i b = ⊥) :
    ¬ ∀ a,r ≤ ⨆ i,f i a := by
  intro hs
  cases isEmpty_or_nonempty I with
  | inl hI =>
    let := hI
    have hx := hs (Classical.arbitrary A)
    simp only [iSup_of_empty] at hx
    exact hr (bot_unique hx)
  | inr hI =>
    let := hI
    obtain ⟨e,he⟩ := exists_surjective_nat I
    obtain ⟨p,hp⟩ := dense hr
    let g : ℕ → A → Completion P := fun n a => r ⊓ f (e n) a
    have hg : ∀ n,value p ≤ ⨆ a,g n a := by
      intro n
      change value p ≤ ⨆ a,r ⊓ f (e n) a
      rw [← inf_iSup_eq,inf_eq_left.mpr (ht (e n))]
      exact hp
    have hgd : ∀ n a b,a ≠ b → g n a ⊓ g n b = ⊥ := by
      intro n a b hab
      change (r ⊓ f (e n) a) ⊓ (r ⊓ f (e n) b) = ⊥
      calc
        _ = r ⊓ f (e n) a ⊓ f (e n) b := by ac_rfl
        _ = ⊥ := hd (e n) a b hab
    apply h.no_countable_enumeration p g hg hgd
    intro a
    have hv : r ≤ ⨆ n,f (e n) a := (hs a).trans (iSup_le fun i => by
      obtain ⟨n,rfl⟩ := he i
      exact le_iSup (fun n => f (e n) a) n)
    change value p ≤ ⨆ n,r ⊓ f (e n) a
    rw [← inf_iSup_eq,inf_eq_left.mpr hv]
    exact hp

theorem Proper.surjectionValue_eq_bot [Countable I] [Uncountable A]
    (h : Proper P) (ι : I → PSet.{u}) (a : A → PSet.{u})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j)
    (f : BVSet.{u,u} (Completion P)) :
    surjectionValue f (check (PSet.mk I ι)) (check (PSet.mk A a)) = ⊥ := by
  by_contra hr
  let r := surjectionValue f (check (PSet.mk I ι)) (check (PSet.mk A a))
  have hf : r ≤ functionValue f (check (PSet.mk I ι)) (check (PSet.mk A a)) :=
    surjectionValue_function f _ _
  exact h.no_countable_collapse r hr
    (fun i x => graphValue f (check (ι i)) (check (a x)))
    (fun i => hf.trans (functionValue_checked_total f ι a i))
    (functionValue_checked_unique f ι a ha r hf) (surjectionValue_checked_range f ι a)

theorem Proper.no_internal_surjection [Countable I] [Uncountable A]
    (h : Proper P) (ι : I → PSet.{u}) (a : A → PSet.{u})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j)
    (J : Order.Ideal (Completion P)) [J.IsPrime] (f : QuotModel J) :
    ¬ surjectiveGraph f (ground J (PSet.mk I ι)) (ground J (PSet.mk A a)) := by
  obtain ⟨f,rfl⟩ := quotientName_surjective J f
  rw [ground,ground,surjectionValue_quotient,h.surjectionValue_eq_bot ι a ha f]
  exact fun hn => hn J.bot_mem

/-- For targets of uncountable ground cardinality, properness together
with the aleph-two chain condition excludes every collapse by a smaller
ground domain. -/
theorem proper_chain_no_internal_surjection_uncountable [Uncountable A]
    (hp : Proper P) (hc : ChainCondition P (Order.succ ℵ₁))
    (hI : #I < #A) (ι : I → PSet.{u}) (a : A → PSet.{u})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j)
    (J : Order.Ideal (Completion P)) [J.IsPrime] (f : QuotModel J) :
    ¬ surjectiveGraph f (ground J (PSet.mk I ι)) (ground J (PSet.mk A a)) := by
  by_cases hA : Order.succ ℵ₁ ≤ #A
  · exact hc.completion.no_internal_surjection
      (isRegular_succ aleph0_lt_aleph_one.le) hA hI ι a ha J f
  · have hA' : #A ≤ ℵ₁ := Order.lt_succ_iff.mp (lt_of_not_ge hA)
    have hi : #I ≤ ℵ₀ := lt_aleph_one_iff.mp (hI.trans_le hA')
    let : Countable I := mk_le_aleph0_iff.mp hi
    exact hp.no_internal_surjection ι a ha J f

variable {C : Type u} [CompleteBooleanAlgebra C]

theorem finite_surjectionValue_eq_bot [Finite I] (hI : #I < #A)
    (ι : I → PSet.{u}) (a : A → PSet.{u})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j) (f : BVSet.{u,u} C) :
    surjectionValue f (check (PSet.mk I ι)) (check (PSet.mk A a)) = ⊥ := by
  by_contra hr
  let r := surjectionValue f (check (PSet.mk I ι)) (check (PSet.mk A a))
  have hf : r ≤ functionValue f (check (PSet.mk I ι)) (check (PSet.mk A a)) :=
    surjectionValue_function f _ _
  exact finite_no_surjection hI r hr
    (fun i x => graphValue f (check (ι i)) (check (a x)))
    (fun i => hf.trans (functionValue_checked_total f ι a i))
    (functionValue_checked_unique f ι a ha r hf) (surjectionValue_checked_range f ι a)

theorem finite_no_internal_surjection [Finite I] (hI : #I < #A)
    (ι : I → PSet.{u}) (a : A → PSet.{u})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j)
    (J : Order.Ideal C) [J.IsPrime] (f : QuotModel J) :
    ¬ surjectiveGraph f (ground J (PSet.mk I ι)) (ground J (PSet.mk A a)) := by
  obtain ⟨f,rfl⟩ := quotientName_surjective J f
  rw [ground,ground,surjectionValue_quotient,finite_surjectionValue_eq_bot hI ι a ha f]
  exact fun hn => hn J.bot_mem

/-- Properness and the aleph-two chain condition preserve the comparison
of every pair of ground cardinalities against new surjections. -/
theorem proper_chain_no_internal_surjection
    (hp : Proper P) (hc : ChainCondition P (Order.succ ℵ₁))
    (hI : #I < #A) (ι : I → PSet.{u}) (a : A → PSet.{u})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j)
    (J : Order.Ideal (Completion P)) [J.IsPrime] (f : QuotModel J) :
    ¬ surjectiveGraph f (ground J (PSet.mk I ι)) (ground J (PSet.mk A a)) := by
  by_cases hA : Countable A
  · let : Countable A := hA
    let : Finite I := mk_lt_aleph0_iff.mp (hI.trans_le mk_le_aleph0)
    exact finite_no_internal_surjection hI ι a ha J f
  · let : Uncountable A := not_countable_iff.mp hA
    exact proper_chain_no_internal_surjection_uncountable hp hc hI ι a ha J f

end Michael.Forcing
