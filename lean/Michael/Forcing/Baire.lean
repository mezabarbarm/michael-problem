module

public import Michael.Forcing.Omega
public import Michael.Forcing.Injections
public import Michael.First.Graph
import all BooleanValuedAnalysis.SetTheory.ZF.Powerset

/-! Boolean names for all internal functions from omega to omega. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open _root_.FirstOrder.Language
open Michael.Internal Michael.First

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem ordered_mem_allPairs (x y : BVSet.{0,0} C) :
    (x ∈ᴮ BVSet.omega) ⊓ (y ∈ᴮ BVSet.omega) ≤
      (ordered x y ∈ᴮ allPairs C) := by
  rw [mem_omega_checked,mem_omega_checked,iSup_inf_eq]
  apply iSup_le
  intro i
  rw [inf_iSup_eq]
  apply iSup_le
  intro n
  rw [allPairs,graph,mem_mk]
  apply le_iSup_of_le (i,n)
  simp only [natPair,top_inf_eq,bvEq_ordered]
  exact le_rfl

theorem functionValue_omega_subset (f : BVSet.{0,0} C) :
    functionValue f BVSet.omega BVSet.omega ≤ subsetValue f (allPairs C) := by
  rw [subsetValue_eq_iInf_mem]
  apply le_iInf
  intro p
  rw [le_himp_iff]
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨hf,hp⟩ := (accepted_inf J).mp hr
  obtain ⟨x,hx,y,hy,hp'⟩ := ((functionValue_quotient J f _ _).mpr hf).1
    (quotientName J p) ((belongs_quotientName J p f).mpr hp)
  obtain ⟨x,rfl⟩ := quotientName_surjective J x
  obtain ⟨y,rfl⟩ := quotientName_surjective J y
  have heq : quotientName J p = quotientName J (ordered x y) :=
    Internal.extensionality fun z => (hp' z).trans ((ordered_quotient J x y) z).symm
  apply (belongs_quotientName J p (allPairs C)).mp
  rw [heq,belongs_quotientName]
  rw [belongs_quotientName] at hx hy
  exact fun hn => accepted_meet J hx hy (J.lower (ordered_mem_allPairs x y) hn)

theorem functionValue_omega_total (f : BVSet.{0,0} C) (i : ℕ) :
    functionValue f BVSet.omega BVSet.omega ≤ ⨆ n,Michael.Ultra.Laver.graphDigit f i n := by
  have h := functionValue_total f BVSet.omega BVSet.omega (check (i : Ordinal.{0}).toPSet)
  rw [checked_nat_mem_omega,inf_top_eq,
    exists_omega_checked (graphValue_extensional_right f _)] at h
  exact h

theorem functionValue_omega_unique (f : BVSet.{0,0} C) (i m n : ℕ) (hne : m ≠ n) :
    functionValue f BVSet.omega BVSet.omega ⊓
      (Michael.Ultra.Laver.graphDigit f i m ⊓ Michael.Ultra.Laver.graphDigit f i n) = ⊥ := by
  have h := functionValue_unique f BVSet.omega BVSet.omega
    (check (i : Ordinal.{0}).toPSet) (check (m : Ordinal.{0}).toPSet)
    (check (n : Ordinal.{0}).toPSet)
  rw [checked_nat_mem_omega,inf_top_eq,nat_eq_bot hne] at h
  exact bot_unique (by simpa only [inf_assoc,graphValue,Michael.Ultra.Laver.graphDigit] using h)

theorem functionValue_le_graphSpace (f : BVSet.{0,0} C) :
    functionValue f BVSet.omega BVSet.omega ≤ (f ∈ᴮ graphSpace C) :=
  graph_mem_of_function (functionValue_omega_subset f) (functionValue_omega_total f)
    (functionValue_omega_unique f)

theorem graph_function_quotient (d : DigitName C) (J : Order.Ideal C) [hJ : J.IsPrime] :
    functionGraph (quotientName J (graph d.val))
      (quotientName J BVSet.omega) (quotientName J BVSet.omega) := by
  let w : ℕ × ℕ → C := fun p => d.val p.1 p.2
  let a : ℕ × ℕ → BVSet.{0,0} C := fun p => check (p.1 : Ordinal.{0}).toPSet
  let b : ℕ × ℕ → BVSet.{0,0} C := fun p => check (p.2 : Ordinal.{0}).toPSet
  change functionGraph (quotientName J (Injection.pairs w a b)) _ _
  apply Injection.quotient_function w a b ⊤ BVSet.omega BVSet.omega J
    hJ.toIsProper.top_notMem
  · intro p
    rw [checked_nat_mem_omega]
    exact le_top
  · intro p
    rw [checked_nat_mem_omega]
    exact le_top
  · intro x
    rw [top_inf_eq,mem_omega_checked]
    apply iSup_le
    intro i
    calc
      (x =ᴮ check (i : Ordinal.{0}).toPSet) =
          (⨆ n,d.val i n) ⊓ (x =ᴮ check (i : Ordinal.{0}).toPSet) := by
        rw [(d.property i).1,top_inf_eq]
      _ ≤ ⨆ p : ℕ × ℕ,w p ⊓ (x =ᴮ a p) := by
        rw [iSup_inf_eq]
        exact iSup_le fun n => le_iSup_of_le (i,n) le_rfl
  · rintro ⟨i,m⟩ ⟨j,n⟩
    change (⊤ : C) ⊓ d.val i m ⊓ d.val j n ⊓
      (check (i : Ordinal.{0}).toPSet =ᴮ check (j : Ordinal.{0}).toPSet) ≤
        (check (m : Ordinal.{0}).toPSet =ᴮ check (n : Ordinal.{0}).toPSet)
    by_cases hij : i = j
    · subst j
      by_cases hmn : m = n
      · subst n
        rw [bvEq_refl (check (𝔹 := C) (m : Ordinal.{0}).toPSet)]
        exact le_top
      · rw [top_inf_eq,(d.property i).2 _ _ hmn,bot_inf_eq]
        exact bot_le
    · rw [nat_eq_bot hij,inf_bot_eq]
      exact bot_le

theorem graphSpace_le_functionValue (f : BVSet.{0,0} C) :
    (f ∈ᴮ graphSpace C) ≤ functionValue f BVSet.omega BVSet.omega := by
  rw [graphSpace,mem_mk]
  apply iSup_le
  intro d
  rw [top_inf_eq]
  apply (forces_iff_prime _ _).mpr
  intro J hJ he
  apply (functionValue_quotient J f _ _).mp
  rw [(quotientName_eq J f (graph d.val)).mpr he]
  exact graph_function_quotient d J

theorem functionValue_eq_graphSpace (f : BVSet.{0,0} C) :
    functionValue f BVSet.omega BVSet.omega = (f ∈ᴮ graphSpace C) :=
  le_antisymm (functionValue_le_graphSpace f) (graphSpace_le_functionValue f)

/-- Exact identification with the Baire-space predicate in the object theory. -/
theorem baire_quotient (J : Order.Ideal C) [J.IsPrime] :
    baireSpace (quotientName J (graphSpace C)) (quotientName J BVSet.omega) := by
  intro f
  obtain ⟨f,rfl⟩ := quotientName_surjective J f
  rw [belongs_quotientName,functionValue_quotient,functionValue_eq_graphSpace]

end Michael.Forcing
