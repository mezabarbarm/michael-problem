module

public import Michael.Forcing.FunctionNames
public import BooleanValuedAnalysis.SetTheory.ZF.Infinity
import all BooleanValuedAnalysis.SetTheory.ZF.Infinity
import all Mathlib.SetTheory.ZFC.PSet

/-! The internal natural numbers, including arbitrary mixed members. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Forcing

open Michael.Internal

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

theorem empty_quotient (J : Order.Ideal C) [J.IsPrime] :
    isEmptySet (quotientName J (∅ : BVSet.{u,u} C)) := by
  intro z
  obtain ⟨z,rfl⟩ := quotientName_surjective J z
  rw [belongs_quotientName,BVSet.mem_empty]
  exact fun h => h J.bot_mem

theorem successor_quotient (J : Order.Ideal C) [J.IsPrime] (x : BVSet.{u,u} C) :
    isSuccessor (quotientName J x) (quotientName J (BVSet.succ x)) := by
  intro z
  obtain ⟨z,rfl⟩ := quotientName_surjective J z
  simp only [belongs_quotientName,mem_succ,accepted_sup,quotientName_eq]

theorem inductive_omega_quotient (J : Order.Ideal C) [hJ : J.IsPrime] :
    inductiveSet (quotientName J (BVSet.omega : BVSet.{u,u} C)) := by
  constructor
  · refine ⟨quotientName J ∅,?_,empty_quotient J⟩
    rw [belongs_quotientName,mem_empty_omega]
    exact hJ.toIsProper.top_notMem
  · intro x hx
    obtain ⟨x,rfl⟩ := quotientName_surjective J x
    refine ⟨quotientName J (BVSet.succ x),?_,successor_quotient J x⟩
    rw [belongs_quotientName] at hx ⊢
    exact fun hn => hx (J.lower (mem_le_mem_succ_omega x) hn)

noncomputable def inductiveValue (A : BVSet.{u,u} C) : C :=
  truth (inductiveSetF (0 : Fin 1)) (fun e : Empty => nomatch e) ![A]

theorem inductiveValue_quotient (J : Order.Ideal C) [J.IsPrime] (A : BVSet.{u,u} C) :
    inductiveSet (quotientName J A) ↔ inductiveValue A ∉ J := by
  have h := realize_iff_accepted J (inductiveSetF (0 : Fin 1))
    (fun e : Empty => nomatch e) ![A]
  simpa [realize_inductiveSet,inductiveValue] using h

theorem inductiveValue_natName (A : BVSet.{u,u} C) (n : ℕ) :
    inductiveValue A ≤ (natName n ∈ᴮ A) := by
  induction n with
  | zero =>
    apply (forces_iff_prime _ _).mpr
    intro J hJ hA
    obtain ⟨e,he,he'⟩ := ((inductiveValue_quotient J A).mpr hA).1
    have heq : e = quotientName J (∅ : BVSet.{u,u} C) :=
      Internal.extensionality fun z => iff_of_false (he' z) (empty_quotient J z)
    simpa only [heq,natName_zero,belongs_quotientName] using he
  | succ n ih =>
    apply (forces_iff_prime _ _).mpr
    intro J hJ hA
    have hn : belongs (quotientName J (natName n)) (quotientName J A) := by
      rw [belongs_quotientName]
      exact fun hb => hA (J.lower ih hb)
    obtain ⟨y,hy,hy'⟩ := ((inductiveValue_quotient J A).mpr hA).2 _ hn
    have heq : y = quotientName J (BVSet.succ (natName n)) :=
      Internal.extensionality fun z => (hy' z).trans ((successor_quotient J (natName n)) z).symm
    simpa only [heq,natName_succ,belongs_quotientName] using hy

theorem inductiveValue_omega_subset (A x : BVSet.{u,u} C) :
    inductiveValue A ⊓ (x ∈ᴮ BVSet.omega) ≤ (x ∈ᴮ A) := by
  rw [mem_omega,inf_iSup_eq]
  apply iSup_le
  intro n
  have he : inductiveValue A ⊓ (x =ᴮ natName n) ≤
      (natName n =ᴮ x) ⊓ (natName n ∈ᴮ A) := by
    rw [bvEq_symm (natName n) x]
    exact le_inf inf_le_right (inf_le_left.trans (inductiveValue_natName A n))
  exact he.trans (mem_congr_left _ _ _)

/-- This is the literal least-inductive-set predicate of Statement.lean.
The minimality argument is Boolean-valued before passing to a prime quotient. -/
theorem omega_quotient (J : Order.Ideal C) [J.IsPrime] :
    omegaSet (quotientName J (BVSet.omega : BVSet.{u,u} C)) := by
  refine ⟨inductive_omega_quotient J,?_⟩
  intro A hA x hx
  obtain ⟨A,rfl⟩ := quotientName_surjective J A
  obtain ⟨x,rfl⟩ := quotientName_surjective J x
  rw [inductiveValue_quotient] at hA
  rw [belongs_quotientName] at hx ⊢
  exact fun hn => accepted_meet J hA hx (J.lower (inductiveValue_omega_subset A x) hn)

theorem check_insert_self (x : PSet.{u}) :
    check (𝔹 := C) (insert x x) = BVSet.succ (check x) := by
  cases x with
  | mk I a =>
    change check (PSet.insert (PSet.mk I a) (PSet.mk I a)) = _
    unfold PSet.insert BVSet.succ
    simp only [check_mk,mk_index,mk_child,mk_weight]
    congr 1
    · funext i
      cases i <;> rfl
    · funext i
      cases i <;> rfl

theorem check_ofNat (n : ℕ) :
    check (𝔹 := C) (PSet.ofNat n) = (natName n : BVSet.{u,u} C) := by
  induction n with
  | zero =>
    change BVSet.mk PEmpty _ _ = BVSet.mk PEmpty _ _
    congr 1 <;> funext i <;> exact i.elim
  | succ n ih => rw [PSet.ofNat,check_insert_self,ih,natName_succ]

theorem check_omega : check (𝔹 := C) PSet.omega = (BVSet.omega : BVSet.{u,u} C) := by
  unfold PSet.omega BVSet.omega
  rw [check_mk]
  congr 1
  funext n
  exact check_ofNat n.down

theorem ordinal_nat_equiv_ofNat (n : ℕ) :
    PSet.Equiv (n : Ordinal.{u}).toPSet (PSet.ofNat.{u} n) := by
  apply ZFSet.eq.mp
  change (n : Ordinal.{u}).toZFSet = ZFSet.mk (PSet.ofNat n)
  induction n with
  | zero => exact Ordinal.toZFSet_zero
  | succ n ih =>
    rw [Nat.cast_succ,Ordinal.toZFSet_add_one,ih]
    rfl

theorem checked_nat_eq (n : ℕ) :
    ((check (n : Ordinal.{u}).toPSet : BVSet.{u,u} C) =ᴮ natName n) = ⊤ := by
  rw [← check_ofNat]
  exact check_bvEq_top_of_equiv (ordinal_nat_equiv_ofNat n)

theorem mem_omega_checked (x : BVSet.{u,u} C) :
    (x ∈ᴮ BVSet.omega) = ⨆ n : ℕ,(x =ᴮ check (n : Ordinal.{u}).toPSet) := by
  rw [mem_omega]
  apply iSup_congr
  intro n
  apply le_antisymm
  · have h := bvEq_trans x (natName n) (check (n : Ordinal.{u}).toPSet)
    rw [bvEq_symm (natName n) _,checked_nat_eq,inf_top_eq] at h
    exact h
  · have h := bvEq_trans x (check (n : Ordinal.{u}).toPSet) (natName n)
    rwa [checked_nat_eq,inf_top_eq] at h

theorem checked_nat_mem_omega (n : ℕ) :
    ((check (n : Ordinal.{u}).toPSet : BVSet.{u,u} C) ∈ᴮ BVSet.omega) = ⊤ := by
  rw [mem_omega_checked]
  exact top_unique (le_iSup_of_le n (bvEq_refl _).ge)

theorem exists_omega_checked {φ : BVSet.{u,u} C → C} (hφ : Extensional φ) :
    (⨆ x,(x ∈ᴮ BVSet.omega) ⊓ φ x) =
      ⨆ n : ℕ,φ (check (n : Ordinal.{u}).toPSet) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    rw [mem_omega_checked,iSup_inf_eq]
    exact iSup_le fun n => le_iSup_of_le n (hφ x _)
  · exact iSup_le fun n => le_iSup_of_le (check (n : Ordinal.{u}).toPSet)
      (by rw [checked_nat_mem_omega,top_inf_eq])

end Michael.Forcing
