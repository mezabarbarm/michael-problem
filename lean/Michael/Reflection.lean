module

public import Michael.Combinatorics
public import Michael.Ordinals
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-!
# Tables and closure points for §10

This file handles the order-theoretic part of Lemma 10.2.
Membership in an intermediate model must be established separately, using
the sequence of names in the ground model. Closure of the range alone
does not establish such membership.
-/

@[expose] public section

open Set Cardinal Order

namespace Michael

abbrev Output := Kappa × B × B
abbrev Table := Set ((B × Kappa) × Output)

/-- The actual graph restricted to the rectangle in Lemma 10.2. -/
def restrictTable (A : Set B) (δ : Kappa) (H : B → Kappa → Output) : Table :=
  {p | p.1.1 ∈ A ∧ p.1.2 < δ ∧ H p.1.1 p.1.2 = p.2}

/-- Closure of a rectangle under the three output coordinates. -/
def MapsBelow (A : Set B) (δ : Kappa) (H : B → Kappa → Output) : Prop :=
  ∀ x ∈ A, ∀ i < δ, (H x i).1 < δ ∧ (H x i).2.1 ∈ A ∧ (H x i).2.2 ∈ A

/-- The stages selected in Lemma 10.1 have cofinality ω₁. -/
def Cuts (S : Set Kappa) : Prop :=
  ∀ δ ∈ S, Order.cof (Iio δ) = ℵ₁

/-- The direction of (10.1) used at cofinality ω₁. -/
def ContinuousStages (A : Kappa → Set B) : Prop :=
  ∀ δ, Order.cof (Iio δ) = ℵ₁ → ∀ x ∈ A δ, ∃ ξ < δ, x ∈ A ξ

/-- The two inputs from the forcing argument in Lemma 10.2. A uniform
stage bound localizes all three outputs on each earlier rectangle.
The second clause records the separate obligation to evaluate a single
ground sequence of names in the intermediate model. -/
def TableData (A : Kappa → Set B) (old : Kappa → Table → Prop)
    (H : B → Kappa → Output) : Prop :=
  ∃ ρ : Kappa → Kappa,
    (∀ ξ, ∀ x ∈ A ξ, ∀ i < ξ,
      (H x i).1 < ρ ξ ∧ (H x i).2.1 ∈ A (ρ ξ) ∧ (H x i).2.2 ∈ A (ρ ξ)) ∧
    (∀ δ, (∀ ξ < δ, ρ ξ < δ) → old δ (⋃ ξ < δ, restrictTable (A ξ) ξ H))

theorem countableBoundsBelow_of_cof {δ : Kappa} (h : Order.cof (Iio δ) = ℵ₁) :
    CountableBoundsBelow δ := by
  intro S hS hs
  have hcof : ℵ₀ < Order.cof (Iio δ) := by rw [h]; exact aleph0_lt_aleph_one
  have hc : ((Subtype.val : Iio δ → Kappa) ⁻¹' S).Countable :=
    hS.preimage Subtype.val_injective
  obtain ⟨j, hj⟩ := countableBounds_of_cof hcof _ hc
  exact ⟨j.val, j.property, fun i hi => hj ⟨i, hs i hi⟩ hi⟩

/-- A set of at most ℵ₁ stages has a strict upper bound in ω₂. -/
theorem small_stages_bounded {S : Set Kappa} (hS : #S ≤ ℵ₁) :
    ∃ δ : Kappa, ∀ ξ ∈ S, ξ < δ := by
  apply not_isCofinal_iff.mp
  intro hc
  have h := (cof_le hc).trans hS
  rw [cof_kappa] at h
  exact (lt_succ _).not_ge h

/-- The containment argument of §10 before Lemma 10.2 uses no assumption
that the family itself belongs to one of the intermediate models. -/
theorem small_at {A : Kappa → Set B} {S : Set Kappa} (hmono : Monotone A)
    (hcover : ∀ x : B, ∃ ξ, x ∈ A ξ) (hs : IsStationary S)
    (F : Set B) (hF : #F ≤ ℵ₁) : ∃ δ ∈ S, F ⊆ A δ := by
  choose stage hstage using hcover
  obtain ⟨η, hη⟩ := small_stages_bounded (S := stage '' F) (mk_image_le.trans hF)
  obtain ⟨δ, hδ, hηδ⟩ := hs.isCofinal η
  exact ⟨δ, hδ, fun x hx =>
    hmono ((hη _ (mem_image_of_mem stage hx)).le.trans hηδ) (hstage x)⟩

theorem closure_club (ρ : Kappa → Kappa) :
    IsClub {δ : Kappa | ∀ ξ < δ, ρ ξ < δ} := by
  let _ : IsRegularCardinalOrder Kappa := ⟨by
    rw [cof_kappa]
    exact (Ordinal.type_toType _).le⟩
  have hcof : ℵ₀ < Order.cof Kappa := by
    rw [cof_kappa]
    exact aleph0_lt_aleph_one.trans_le (le_succ _)
  let _ : NoMaxOrder Kappa := ⟨fun i => by
    obtain ⟨j, hj⟩ := countableBounds_kappa {i} (countable_singleton _)
    exact ⟨j, hj i rfl⟩⟩
  exact IsClub.diag (f := fun ξ => Ioi (ρ ξ)) hcof.ne' (fun ξ => isClub_Ioi (ρ ξ))

theorem rectangle_stage {A : Kappa → Set B} {δ : Kappa}
    (hmono : Monotone A) (hcont : ContinuousStages A)
    (hδ : Order.cof (Iio δ) = ℵ₁) {x : B} (hx : x ∈ A δ)
    {i : Kappa} (hi : i < δ) : ∃ ξ < δ, x ∈ A ξ ∧ i < ξ := by
  obtain ⟨η, hη, hxη⟩ := hcont δ hδ x hx
  obtain ⟨j, hj, hij⟩ := (countableBoundsBelow_of_cof hδ).above hi
  exact ⟨max η j, max_lt hη hj, hmono (le_max_left _ _) hxη, hij.trans_le (le_max_right _ _)⟩

/-- Union of the earlier graphs equals the full graph on this rectangle. -/
theorem table_union {A : Kappa → Set B} {δ : Kappa}
    (hmono : Monotone A) (hcont : ContinuousStages A)
    (hδ : Order.cof (Iio δ) = ℵ₁) (H : B → Kappa → Output) :
    (⋃ ξ < δ, restrictTable (A ξ) ξ H) = restrictTable (A δ) δ H := by
  ext p
  simp only [restrictTable, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨ξ, hξ, hx, hi, hv⟩
    exact ⟨hmono hξ.le hx, hi.trans hξ, hv⟩
  · rintro ⟨hx, hi, hv⟩
    obtain ⟨ξ, hξ, hxξ, hiξ⟩ := rectangle_stage hmono hcont hδ hx hi
    exact ⟨ξ, hξ, hxξ, hiξ, hv⟩

/-- The club conclusion of Lemma 10.2, conditional on localization and
internal evaluation of the table names. -/
theorem reflect_club {A : Kappa → Set B} {old : Kappa → Table → Prop}
    {H : B → Kappa → Output} (hmono : Monotone A) (hcont : ContinuousStages A)
    (hdata : TableData A old H) :
    ∃ C : Set Kappa, IsClub C ∧ ∀ δ ∈ C, Order.cof (Iio δ) = ℵ₁ →
      MapsBelow (A δ) δ H ∧ old δ (restrictTable (A δ) δ H) := by
  obtain ⟨ρ, hρ, heval⟩ := hdata
  refine ⟨_, closure_club ρ, ?_⟩
  intro δ hcl hδ
  constructor
  · intro x hx i hi
    obtain ⟨ξ, hξ, hxξ, hiξ⟩ := rectangle_stage hmono hcont hδ hx hi
    obtain ⟨ho, hr, hs⟩ := hρ ξ x hxξ i hiξ
    have hlt := hcl ξ hξ
    exact ⟨ho.trans hlt, hmono hlt.le hr, hmono hlt.le hs⟩
  · rw [← table_union hmono hcont hδ H]
    exact heval δ hcl

/-- Intersect the club of Lemma 10.2 with a stationary set of indices
as in Lemma 10.1. Both model-theoretic inputs are explicit hypotheses. -/
theorem reflect_at {A : Kappa → Set B} {old : Kappa → Table → Prop}
    {S : Set Kappa} {H : B → Kappa → Output}
    (hmono : Monotone A) (hcont : ContinuousStages A) (hdata : TableData A old H)
    (hs : IsStationary S) (hcuts : Cuts S) :
    ∃ δ ∈ S, CountableBoundsBelow δ ∧ MapsBelow (A δ) δ H ∧
      old δ (restrictTable (A δ) δ H) := by
  obtain ⟨C, hC, hc⟩ := reflect_club hmono hcont hdata
  obtain ⟨δ, hd, hδ⟩ := hs hC
  exact ⟨δ, hd, countableBoundsBelow_of_cof (hcuts δ hd), hc δ hδ (hcuts δ hd)⟩

end Michael
