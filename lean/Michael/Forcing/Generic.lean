module

public import Michael.Forcing.Completion
public import Michael.Forcing.Quotient
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# The name of the generic filter in the Boolean completion

A choice of well ordering codes the conditions of any small preorder by
distinct von Neumann ordinals. We compute membership of these names in the
canonical generic name, and the truth value of meeting a ground family.
The maximum principle supplies a possibly mixed witness to the intersection.
It need not give an externally fixed member of that family in a prime quotient.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet

namespace Michael.Forcing

universe u

variable {𝔹 : Type u} [CompleteBooleanAlgebra 𝔹]

/-- Existential quantification over a ground set reduces to a join over its
given indices, even when the set has noncanonical representatives. -/
theorem exists_check_family {ι : Type u} (f : ι → PSet.{u})
    {φ : BVSet.{u,u} 𝔹 → 𝔹} (hφ : Extensional φ) :
    (⨆ x, (x ∈ᴮ check (PSet.mk ι f)) ⊓ φ x) = ⨆ i, φ (check (f i)) := by
  simp only [check_mk, mem_mk, top_inf_eq]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rw [iSup_inf_eq]
    exact iSup_le fun i => le_iSup_of_le i (hφ x (check (f i)))
  · refine iSup_le fun i => le_iSup_of_le (check (f i)) (le_inf ?_ le_rfl)
    apply le_iSup_of_le i
    rw [bvEq_refl]
    exact le_top

/-- The maximum principle realizes the value of an intersection. -/
theorem maximum_intersection (a b : BVSet.{u,u} 𝔹) :
    ∃ z, (z ∈ᴮ a) ⊓ (z ∈ᴮ b) = ⨆ x, (x ∈ᴮ a) ⊓ (x ∈ᴮ b) := by
  apply exists_maximum_of_extensional (fun x => (x ∈ᴮ a) ⊓ (x ∈ᴮ b))
  intro x y
  exact le_inf
    ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (mem_congr_left x y a))
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (mem_congr_left x y b))

namespace Completion

variable {P : Type u} [Preorder P]

/-- A ground label, injective up to extensional equality of pre-sets. -/
noncomputable def code (p : P) : PSet.{u} :=
  (Ordinal.typein WellOrderingRel p).toPSet

omit [Preorder P] in
theorem code_injective {p q : P} (h : PSet.Equiv (code p) (code q)) : p = q :=
  Ordinal.typein_injective WellOrderingRel (Ordinal.toZFSet_injective (ZFSet.eq.mpr h))

/-- The pre-set coding a ground family of conditions. -/
noncomputable def family (D : Set P) : PSet.{u} := PSet.mk D fun d => code d.val

/-- Boolean name of the generic filter. -/
noncomputable def generic (P : Type u) [Preorder P] : BVSet.{u,u} (Completion P) :=
  BVSet.mk P (fun p => check (code p)) value

theorem check_mem_generic (p : P) :
    (check (code p) ∈ᴮ generic P) = value p := by
  rw [generic, mem_mk]
  apply le_antisymm
  · refine iSup_le fun q => ?_
    by_cases h : p = q
    · subst q
      exact inf_le_left
    rw [check_bvEq_bot_of_not_equiv (fun he => h (code_injective he)), inf_bot_eq]
    exact bot_le
  · apply le_iSup_of_le p
    rw [bvEq_refl, inf_top_eq]

theorem generic_subset (x : BVSet.{u,u} (Completion P)) :
    (x ∈ᴮ generic P) ≤ (x ∈ᴮ check (family (Set.univ : Set P))) := by
  simp only [generic, family, check_mk, mem_mk, top_inf_eq]
  exact iSup_le fun p => le_iSup_of_le (⟨p, Set.mem_univ p⟩ : (Set.univ : Set P)) inf_le_right

theorem generic_upward {p q : P} (h : p ≤ q) :
    (check (code p) ∈ᴮ generic P) ≤ (check (code q) ∈ᴮ generic P) := by
  rw [check_mem_generic, check_mem_generic]
  exact value_mono h

theorem generic_meet_value (D : Set P) :
    (⨆ x, (x ∈ᴮ check (family D)) ⊓ (x ∈ᴮ generic P)) = sSup (value '' D) := by
  rw [family, exists_check_family _ (extensional_mem_left (generic P)), sSup_image']
  simp only [check_mem_generic]

/-- A ground family is predense below p exactly when that region admits
a single name forced to meet the family and the generic filter. -/
theorem predense_iff_witness {p : P} {D : Set P} :
    PredenseBelow p D ↔ ∃ x : BVSet.{u,u} (Completion P),
      Forces (value p) (x ∈ᴮ check (family D)) ∧ Forces (value p) (x ∈ᴮ generic P) := by
  rw [predenseBelow_iff, ← generic_meet_value]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := maximum_intersection (check (family D)) (generic P)
    rw [← hx] at h
    exact ⟨x, h.trans inf_le_left, h.trans inf_le_right⟩
  · rintro ⟨x, h₁, h₂⟩
    exact le_iSup_of_le x (le_inf h₁ h₂)

theorem generic_meets_dense {D : Set P} (hD : ∀ p, ∃ d ∈ D, d ≤ p) :
    ∃ x : BVSet.{u,u} (Completion P),
      (x ∈ᴮ check (family D)) = ⊤ ∧ (x ∈ᴮ generic P) = ⊤ := by
  obtain ⟨x, hx⟩ := maximum_intersection (check (family D)) (generic P)
  rw [generic_meet_value, sSup_image_eq_top_iff_predense.mpr (fun p => ?_)] at hx
  · exact ⟨x, top_unique (hx.ge.trans inf_le_left), top_unique (hx.ge.trans inf_le_right)⟩
  · obtain ⟨d, hd, hdp⟩ := hD p
    exact ⟨d, hd, d, hdp, le_rfl⟩

/-- The witness in a prime quotient may be a mixed name. -/
theorem quotient_meets_dense (I : Order.Ideal (Completion P)) [hi : I.IsPrime]
    {D : Set P} (hD : ∀ p, ∃ d ∈ D, d ≤ p) :
    ∃ x : QuotModel I,
      quotientMem I x (quotientName I (check (family D))) ∧
      quotientMem I x (quotientName I (generic P)) := by
  obtain ⟨x, hx, hx'⟩ := generic_meets_dense hD
  refine ⟨quotientName I x, ?_, ?_⟩
  · change (x ∈ᴮ check (family D)) ∉ I
    rw [hx]
    exact hi.toIsProper.top_notMem
  · change (x ∈ᴮ generic P) ∉ I
    rw [hx']
    exact hi.toIsProper.top_notMem

end Completion

end Michael.Forcing
