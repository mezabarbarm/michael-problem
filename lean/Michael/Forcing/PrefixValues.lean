module

public import Michael.Forcing.InternalBasis
public import Michael.Forcing.FamilyUnion
public import Mathlib.Order.Lattice.Nat

/-! Agreement on an internal initial segment of the natural numbers. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.Internal Michael.First

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def coordinateAgree (f g k : BVSet.{0,0} C) : C :=
  ⨅ z : BVSet.{0,0} C,(graphValue f k z ⇨ graphValue g k z) ⊓
    (graphValue g k z ⇨ graphValue f k z)

theorem coordinateAgree_extensional (f g : BVSet.{0,0} C) :
    Extensional (coordinateAgree f g) :=
  extensional_inf fun z => extensional_meet
    (extensional_imp (graphValue_extensional_left f z) (graphValue_extensional_left g z))
    (extensional_imp (graphValue_extensional_left g z) (graphValue_extensional_left f z))

noncomputable def prefixValue (f g m : BVSet.{0,0} C) : C :=
  ⨅ k : BVSet.{0,0} C,(k ∈ᴮ m) ⇨ coordinateAgree f g k

theorem coordinateAgree_quotient (J : Order.Ideal C) [J.IsPrime] (f g k : BVSet.{0,0} C) :
    (∀ z,graphAt (quotientName J f) (quotientName J k) z ↔
      graphAt (quotientName J g) (quotientName J k) z) ↔ coordinateAgree f g k ∉ J := by
  rw [coordinateAgree,accepted_forall_extensional J
    (extensional_meet
      (extensional_imp (graphValue_extensional_right f k) (graphValue_extensional_right g k))
      (extensional_imp (graphValue_extensional_right g k) (graphValue_extensional_right f k)))]
  constructor
  · intro h z
    rw [accepted_inf,accepted_imp,accepted_imp]
    exact ⟨fun hf => (graphValue_quotient J g k z).mp
      ((h (quotientName J z)).mp ((graphValue_quotient J f k z).mpr hf)),
      fun hg => (graphValue_quotient J f k z).mp
      ((h (quotientName J z)).mpr ((graphValue_quotient J g k z).mpr hg))⟩
  · intro h z
    obtain ⟨z,rfl⟩ := quotientName_surjective J z
    have hz := h z
    rw [accepted_inf,accepted_imp,accepted_imp] at hz
    simpa only [graphValue_quotient] using Iff.intro hz.1 hz.2

theorem prefixValue_quotient (J : Order.Ideal C) [J.IsPrime] (f g m : BVSet.{0,0} C) :
    samePrefix (quotientName J f) (quotientName J g) (quotientName J m) ↔ prefixValue f g m ∉ J := by
  rw [prefixValue,accepted_forall_extensional J
    (extensional_imp (extensional_mem_left m) (coordinateAgree_extensional f g))]
  constructor
  · intro h k
    apply (accepted_imp J).mpr
    intro hk
    exact (coordinateAgree_quotient J f g k).mp
      (h _ ((belongs_quotientName J k m).mpr hk))
  · intro h k hk
    obtain ⟨k,rfl⟩ := quotientName_surjective J k
    exact (coordinateAgree_quotient J f g k).mpr
      ((accepted_imp J).mp (h k) ((belongs_quotientName J k m).mp hk))

theorem prefixValue_extensional_left (g m : BVSet.{0,0} C) :
    Extensional (fun f => prefixValue f g m) := by
  intro f h
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨he,hp⟩ := (accepted_inf J).mp hr
  apply (prefixValue_quotient J h g m).mp
  rw [← (quotientName_eq J f h).mpr he]
  exact (prefixValue_quotient J f g m).mpr hp

theorem prefixValue_extensional_right (f m : BVSet.{0,0} C) :
    Extensional (fun g => prefixValue f g m) := by
  intro g h
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨he,hp⟩ := (accepted_inf J).mp hr
  apply (prefixValue_quotient J f h m).mp
  rw [← (quotientName_eq J g h).mpr he]
  exact (prefixValue_quotient J f g m).mpr hp

theorem prefixValue_extensional_length (f g : BVSet.{0,0} C) :
    Extensional (prefixValue f g) := by
  intro m n
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨he,hp⟩ := (accepted_inf J).mp hr
  apply (prefixValue_quotient J f g n).mp
  rw [← (quotientName_eq J m n).mpr he]
  exact (prefixValue_quotient J f g m).mpr hp

theorem prefixValue_refl (f m : BVSet.{0,0} C) : prefixValue f f m = ⊤ := by
  simp only [prefixValue,coordinateAgree,himp_self,inf_top_eq,iInf_top,himp_top]

theorem prefixValue_symm (f g m : BVSet.{0,0} C) : prefixValue f g m = prefixValue g f m := by
  simp only [prefixValue,coordinateAgree,inf_comm]

theorem mem_checked_nat (x : BVSet.{0,0} C) (n : ℕ) :
    (x ∈ᴮ check (n : Ordinal.{0}).toPSet) = ⨆ i < n,(x =ᴮ check (i : Ordinal.{0}).toPSet) := by
  have hn : ∀ n : ℕ,(x ∈ᴮ natName n) = ⨆ i < n,(x =ᴮ natName i) := by
    intro n
    induction n with
    | zero => simp [natName_zero,mem_empty]
    | succ n ih => rw [natName_succ,mem_succ,ih,Nat.iSup_lt_succ]
  rw [mem_eq_of_bvEq_top (checked_nat_eq n),hn]
  apply iSup_congr
  intro i
  apply iSup_congr
  intro _
  apply le_antisymm
  · have h := bvEq_trans x (natName i) (check (i : Ordinal.{0}).toPSet)
    rw [bvEq_symm (natName i) _,checked_nat_eq,inf_top_eq] at h
    exact h
  · have h := bvEq_trans x (check (i : Ordinal.{0}).toPSet) (natName i)
    rwa [checked_nat_eq,inf_top_eq] at h

theorem prefixValue_checked (f g : BVSet.{0,0} C) (n : ℕ) :
    prefixValue f g (check (n : Ordinal.{0}).toPSet) =
      ⨅ i < n,coordinateAgree f g (check (i : Ordinal.{0}).toPSet) := by
  apply le_antisymm
  · apply le_iInf
    intro i
    apply le_iInf
    intro hi
    have h : ((check (i : Ordinal.{0}).toPSet : BVSet.{0,0} C) ∈ᴮ
        check (n : Ordinal.{0}).toPSet) = ⊤ := by
      rw [mem_checked_nat]
      exact top_unique (le_iSup_of_le i (le_iSup_of_le hi (bvEq_refl _).ge))
    exact (iInf_le _ (check (i : Ordinal.{0}).toPSet)).trans (by rw [h,top_himp])
  · apply le_iInf
    intro k
    rw [le_himp_iff,mem_checked_nat,inf_iSup_eq]
    apply iSup_le
    intro i
    rw [inf_iSup_eq]
    apply iSup_le
    intro hi
    rw [inf_comm,bvEq_symm]
    exact (inf_le_inf le_rfl ((iInf_le _ i).trans (iInf_le _ hi))).trans
      (coordinateAgree_extensional f g _ k)

theorem graphValue_at_nat (d : ℕ → ℕ → C) (i : ℕ) (z : BVSet.{0,0} C) :
    graphValue (graph d) (check (i : Ordinal.{0}).toPSet) z =
      ⨆ k,d i k ⊓ (z =ᴮ check (k : Ordinal.{0}).toPSet) := by
  simp only [graphValue,graph,mem_mk,natPair,bvEq_ordered]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨j,k⟩
    by_cases hij : i = j
    · subst j
      simpa only [bvEq_refl,top_inf_eq] using le_iSup
        (fun k => d i k ⊓ (z =ᴮ check (k : Ordinal.{0}).toPSet)) k
    · rw [nat_eq_bot hij,bot_inf_eq,inf_bot_eq]
      exact bot_le
  · apply iSup_le
    intro k
    exact le_iSup_of_le (i,k) (by simp only [bvEq_refl,top_inf_eq]; exact le_rfl)

end Michael.Forcing
