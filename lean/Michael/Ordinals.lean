module

public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Index orders in §§1 and 10

We work with the small well-ordered types of the initial ordinals.
The spaces in §1 may live in any universe.
-/

@[expose] public section

open Set Cardinal Order

namespace Michael

/-- The initial ordinal of cardinality ℵ₁, as a type. -/
abbrev OmegaOne := (ℵ₁ : Cardinal.{0}).ord.ToType

/-- The initial ordinal of cardinality ℵ₂, as a type. -/
abbrev Kappa := (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType

/-- Every countable subset has a strict upper bound in the index order. -/
def CountableBounds (ι : Type*) [LinearOrder ι] : Prop :=
  ∀ S : Set ι, S.Countable → ∃ j, ∀ i ∈ S, i < j

/-- Countable sets below a cut are bounded below that cut. -/
def CountableBoundsBelow {ι : Type*} [LinearOrder ι] (δ : ι) : Prop :=
  ∀ S : Set ι, S.Countable → (∀ i ∈ S, i < δ) → ∃ j < δ, ∀ i ∈ S, i < j

theorem CountableBoundsBelow.nonempty {ι : Type*} [LinearOrder ι] {δ : ι}
    (h : CountableBoundsBelow δ) : ∃ i, i < δ := by
  obtain ⟨i, hi, _⟩ := h ∅ countable_empty (by simp)
  exact ⟨i, hi⟩

theorem CountableBoundsBelow.above {ι : Type*} [LinearOrder ι] {δ i : ι}
    (h : CountableBoundsBelow δ) (hi : i < δ) : ∃ j < δ, i < j := by
  obtain ⟨j, hj, hij⟩ := h {i} (countable_singleton _) (by simpa using hi)
  exact ⟨j, hj, hij i rfl⟩

theorem countableBounds_of_cof {ι : Type*} [LinearOrder ι] (h : ℵ₀ < Order.cof ι) :
    CountableBounds ι := by
  intro S hS
  apply not_isCofinal_iff.mp
  intro hcof
  exact h.not_ge ((cof_le hcof).trans (le_aleph0_iff_set_countable.mpr hS))

theorem mk_omegaOne : #OmegaOne = ℵ₁ := mk_ord_toType _
theorem mk_kappa : #Kappa = Order.succ ℵ₁ := mk_ord_toType _

theorem cof_omegaOne : Order.cof OmegaOne = ℵ₁ :=
  (Ordinal.cof_toType _).trans isRegular_aleph_one.cof_ord

theorem cof_kappa : Order.cof Kappa = Order.succ ℵ₁ :=
  (Ordinal.cof_toType _).trans (isRegular_succ aleph0_lt_aleph_one.le).cof_ord

theorem countableBounds_omegaOne : CountableBounds OmegaOne :=
  countableBounds_of_cof (cof_omegaOne.symm ▸ aleph0_lt_aleph_one)

theorem countableBounds_kappa : CountableBounds Kappa := by
  apply countableBounds_of_cof
  rw [cof_kappa]
  exact aleph0_lt_aleph_one.trans_le (le_succ _)

theorem countable_Iio_omegaOne (i : OmegaOne) : (Iio i).Countable := by
  rw [← le_aleph0_iff_set_countable, ← lt_aleph_one_iff]
  exact (mk_Iio_lt i (by rw [mk_omegaOne]; exact (Ordinal.type_toType _).symm)).trans_eq mk_omegaOne

theorem mk_Iio_kappa (i : Kappa) : #(Iio i) ≤ ℵ₁ := by
  rw [← Order.lt_succ_iff]
  exact (mk_Iio_lt i (by rw [mk_kappa]; exact (Ordinal.type_toType _).symm)).trans_eq mk_kappa

end Michael
