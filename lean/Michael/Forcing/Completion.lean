module

public import Michael.Forcing.Boolean
public import Mathlib.Order.Heyting.Regular
public import Mathlib.Order.UpperLower.Principal

/-!
# Boolean completion of a forcing preorder

Smaller conditions are stronger. Regular lower sets form a complete Boolean
algebra. The image of a condition is the double negation of its lower cone.
This construction works before passing to the separative quotient.
-/

@[expose] public section

open Heyting

namespace Michael.Forcing

universe u

/-- The Boolean completion of the preorder of conditions. -/
abbrev Completion (P : Type u) [Preorder P] := Regular (LowerSet P)

namespace Completion

variable {P : Type u} [Preorder P]

noncomputable instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (Completion P) :=
  { (inferInstance : BooleanAlgebra (Regular (LowerSet P))),
    Regular.gi.liftCompleteLattice with }

/-- The common extension relation uses the original preorder. -/
def Compatible (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

/-- The canonical condition map. -/
noncomputable def value (p : P) : Completion P := Regular.toRegular (LowerSet.Iic p)

variable {p q : P} {a : Completion P}

theorem value_le_iff_mem : value p ≤ a ↔ p ∈ a.val :=
  (Regular.gi.gc (LowerSet.Iic p) a).trans LowerSet.Iic_le

theorem value_mono : Monotone (value : P → Completion P) :=
  fun _ _ h => Regular.toRegular.monotone (LowerSet.Iic_le.mpr h)

theorem value_ne_bot (p : P) : value p ≠ ⊥ := by
  intro h
  exact LowerSet.notMem_bot (value_le_iff_mem.mp h.le)

instance [Nonempty P] : Nontrivial (Completion P) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨value p, ⊥, value_ne_bot p⟩

theorem value_top [OrderTop P] : value (⊤ : P) = ⊤ := by
  rw [value, LowerSet.Iic_top]
  exact Regular.coe_injective isRegular_top

theorem mem_compl_iff {s : LowerSet P} : p ∈ sᶜ ↔ ∀ q ≤ p, q ∉ s := by
  rw [← LowerSet.Iic_le, le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  constructor
  · intro h q hq hqs
    exact LowerSet.notMem_bot (h (show q ∈ LowerSet.Iic p ⊓ s from ⟨hq, hqs⟩))
  · intro h q hq
    exact (h q hq.1 hq.2).elim

theorem mem_regularization {s : LowerSet P} :
    p ∈ (Regular.toRegular s).val ↔ ∀ r ≤ p, ∃ t ≤ r, t ∈ s := by
  change p ∈ sᶜᶜ ↔ _
  simp only [mem_compl_iff, not_forall, not_not, exists_prop]

theorem value_le_value : value p ≤ value q ↔ ∀ r ≤ p, Compatible r q := by
  rw [value_le_iff_mem]
  exact mem_regularization

/-- The condition map has dense image among the positive Boolean elements. -/
theorem dense (ha : a ≠ ⊥) : ∃ p : P, value p ≤ a := by
  by_contra! h
  apply ha
  apply bot_unique
  intro p hp
  exact (h p (value_le_iff_mem.mpr hp)).elim

theorem le_iff_dense :
    value p ≤ a ↔ ∀ q ≤ p, ∃ r ≤ q, value r ≤ a := by
  simp only [value_le_iff_mem]
  conv_lhs => rw [← Regular.toRegular_coe a]
  exact mem_regularization

/-- A Boolean refinement can be pulled back to a genuine strengthening. -/
theorem inf_ne_bot_iff :
    value p ⊓ a ≠ ⊥ ↔ ∃ q ≤ p, value q ≤ a := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := dense h
    obtain ⟨q, hqr, hqp⟩ := value_le_value.mp (hr.trans inf_le_left) r le_rfl
    exact ⟨q, hqp, (value_mono hqr).trans (hr.trans inf_le_right)⟩
  · rintro ⟨q, hqp, hq⟩ hbot
    exact value_ne_bot q (bot_unique ((le_inf (value_mono hqp) hq).trans_eq hbot))

theorem compatible_iff : Compatible p q ↔ value p ⊓ value q ≠ ⊥ := by
  rw [inf_ne_bot_iff]
  constructor
  · rintro ⟨r, hr, hq⟩
    exact ⟨r, hr, value_mono hq⟩
  · rintro ⟨r, hr, hq⟩
    obtain ⟨s, hs, hsq⟩ := value_le_value.mp hq r le_rfl
    exact ⟨s, hs.trans hr, hsq⟩

theorem forces_iff_dense_below :
    Forces (value p) a ↔ ∀ q ≤ p, ∃ r ≤ q, Forces (value r) a :=
  le_iff_dense

theorem decide (p : P) (a : Completion P) :
    ∃ q ≤ p, Forces (value q) a ∨ Forces (value q) aᶜ := by
  obtain ⟨b, hb, hbpos, h⟩ := exists_decision (value_ne_bot p) a
  obtain ⟨q, hq, hqb⟩ := inf_ne_bot_iff.mp (show value p ⊓ b ≠ ⊥ by
    rwa [inf_eq_right.mpr hb])
  exact ⟨q, hq, h.imp (fun hf => hf.mono hqb) (fun hf => hf.mono hqb)⟩

/-- Forcing an arbitrary disjunction is dense local choice of a disjunct. -/
theorem forces_iSup_iff {ι : Sort*} {f : ι → Completion P} :
    Forces (value p) (⨆ i, f i) ↔ ∀ q ≤ p, ∃ r ≤ q, ∃ i, Forces (value r) (f i) := by
  constructor
  · intro h q hq
    have hne : value q ⊓ (⨆ i, f i) ≠ ⊥ := by
      rw [inf_eq_left.mpr ((value_mono hq).trans h)]
      exact value_ne_bot q
    rw [inf_iSup_eq, ne_eq, iSup_eq_bot] at hne
    obtain ⟨i, hi⟩ := not_forall.mp hne
    obtain ⟨r, hr, hrf⟩ := inf_ne_bot_iff.mp hi
    exact ⟨r, hr, i, hrf⟩
  · intro h
    apply forces_iff_dense_below.mpr
    intro q hq
    obtain ⟨r, hr, i, hi⟩ := h q hq
    exact ⟨r, hr, (show value r ≤ f i from hi).trans (le_iSup f i)⟩

/-- Predensity only asks for compatibility with some member. -/
def PredenseBelow (p : P) (D : Set P) : Prop :=
  ∀ q ≤ p, ∃ d ∈ D, Compatible q d

/-- Density asks for a genuine member of D below each condition. -/
def DenseBelow (p : P) (D : Set P) : Prop :=
  ∀ q ≤ p, ∃ d ∈ D, d ≤ q

theorem predenseBelow_iff {D : Set P} :
    PredenseBelow p D ↔ value p ≤ sSup (value '' D) := by
  rw [sSup_image']
  change _ ↔ Forces _ _
  rw [forces_iSup_iff]
  constructor
  · intro h q hq
    obtain ⟨d, hd, r, hrq, hrd⟩ := h q hq
    exact ⟨r, hrq, ⟨d, hd⟩, value_mono hrd⟩
  · intro h q hq
    obtain ⟨r, hrq, d, hrd⟩ := h q hq
    obtain ⟨s, hsr, hsd⟩ := value_le_value.mp hrd r le_rfl
    exact ⟨d, d.property, s, hsr.trans hrq, hsd⟩

theorem denseBelow_iff {D : Set P} (hd : IsLowerSet D) :
    DenseBelow p D ↔ value p ≤ sSup (value '' D) := by
  rw [← predenseBelow_iff]
  constructor
  · intro h q hq
    obtain ⟨d, hd', hdq⟩ := h q hq
    exact ⟨d, hd', d, hdq, le_rfl⟩
  · intro h q hq
    obtain ⟨d, hd', r, hrq, hrd⟩ := h q hq
    exact ⟨r, hd hrd hd', hrq⟩

theorem eq_top_iff : a = ⊤ ↔ ∀ p : P, value p ≤ a := by
  constructor
  · rintro rfl _
    exact le_top
  · intro h
    apply top_unique
    exact fun p _ => value_le_iff_mem.mp (h p)

theorem sSup_image_eq_top_iff_predense {D : Set P} :
    sSup (value '' D) = ⊤ ↔ ∀ p, ∃ d ∈ D, Compatible p d := by
  simp only [eq_top_iff, ← predenseBelow_iff]
  exact ⟨fun h p => h p p le_rfl, fun h _ p _ => h p⟩

theorem sSup_image_eq_top_iff_dense {D : Set P} (hd : IsLowerSet D) :
    sSup (value '' D) = ⊤ ↔ ∀ p, ∃ d ∈ D, d ≤ p := by
  simp only [eq_top_iff, ← denseBelow_iff hd]
  exact ⟨fun h p => h p p le_rfl, fun h _ p _ => h p⟩

/-- The family of all strengthenings is dense precisely for a predense set. -/
theorem sSup_image_eq_top_iff_dense_lower {D : Set P} :
    sSup (value '' D) = ⊤ ↔ ∀ p, ∃ q ≤ p, ∃ d ∈ D, q ≤ d := by
  rw [sSup_image_eq_top_iff_predense]
  constructor
  · intro h p
    obtain ⟨d, hd, q, hqp, hqd⟩ := h p
    exact ⟨q, hqp, d, hd, hqd⟩
  · intro h p
    obtain ⟨q, hqp, d, hd, hqd⟩ := h p
    exact ⟨d, hd, q, hqp, hqd⟩

/-- The separative quotient is realized as the range of the condition map. -/
noncomputable abbrev SepQuot (P : Type u) [Preorder P] := Set.range (value : P → Completion P)

noncomputable def project (p : P) : SepQuot P := ⟨value p, p, rfl⟩

theorem project_surjective : Function.Surjective (project : P → SepQuot P) := by
  rintro ⟨_, p, rfl⟩
  exact ⟨p, rfl⟩

theorem project_mono : Monotone (project : P → SepQuot P) := fun _ _ h => value_mono h

theorem project_le_iff : project p ≤ project q ↔ ∀ r ≤ p, Compatible r q :=
  value_le_value

theorem project_eq_iff : project p = project q ↔
    ∀ r : P, (Compatible r p ↔ Compatible r q) := by
  constructor
  · intro h r
    rw [compatible_iff, compatible_iff, show value p = value q from congrArg Subtype.val h]
  · intro h
    apply le_antisymm
    · exact project_le_iff.mpr fun r hr => (h r).mp ⟨r, le_rfl, hr⟩
    · exact project_le_iff.mpr fun r hr => (h r).mpr ⟨r, le_rfl, hr⟩

theorem compatible_project_iff : Compatible (project p) (project q) ↔ Compatible p q := by
  constructor
  · rintro ⟨c, hc, hc'⟩
    obtain ⟨r, rfl⟩ := project_surjective c
    apply compatible_iff.mpr
    intro h
    exact value_ne_bot r (bot_unique ((le_inf (show value r ≤ value p from hc)
      (show value r ≤ value q from hc')).trans_eq h))
  · rintro ⟨r, hr, hr'⟩
    exact ⟨project r, project_mono hr, project_mono hr'⟩

/-- Failure of order in the quotient is witnessed by an incompatible extension. -/
theorem separative {x y : SepQuot P} (h : ¬ x ≤ y) :
    ∃ z ≤ x, ¬ Compatible z y := by
  obtain ⟨p, rfl⟩ := project_surjective x
  obtain ⟨q, rfl⟩ := project_surjective y
  rw [project_le_iff] at h
  push Not at h
  obtain ⟨r, hr, hi⟩ := h
  exact ⟨project r, project_mono hr, fun hc => hi (compatible_project_iff.mp hc)⟩

theorem dense_project {D : Set P} (hd : ∀ p, ∃ d ∈ D, d ≤ p) :
    ∀ x : SepQuot P, ∃ y ∈ project '' D, y ≤ x := by
  intro x
  obtain ⟨p, rfl⟩ := project_surjective x
  obtain ⟨d, hd', hdp⟩ := hd p
  exact ⟨project d, Set.mem_image_of_mem project hd', project_mono hdp⟩

end Completion

end Michael.Forcing
