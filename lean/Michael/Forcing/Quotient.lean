module

public import Michael.Forcing.Boolean
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.PrimeSeparator

/-!
# First-order semantics of Boolean quotients

The complement of a prime ideal I in a Boolean algebra is an ultrafilter.
A truth value is accepted when it lies outside I. Fullness (the maximum
principle) is essential at the quantifier step of the truth lemma.

An arbitrary prime ideal produces a first-order model of ZFC. There is no
claim that the complementary filter is generic over a given ground model,
or that the external power set of an interpreted set belongs to the model.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory

namespace Michael.Forcing

universe u v

variable {𝔹 : Type u} [CompleteBooleanAlgebra 𝔹]
variable (I : Order.Ideal 𝔹) [hI : I.IsPrime]

include hI in
theorem accepted_meet {x y : 𝔹} (hx : x ∉ I) (hy : y ∉ I) : x ⊓ y ∉ I :=
  fun h => (hI.mem_or_mem h).elim hx hy

include hI in
theorem accepted_imp {x y : 𝔹} : (x ⇨ y) ∉ I ↔ (x ∉ I → y ∉ I) := by
  constructor
  · exact fun h hx hy => accepted_meet I h hx (I.lower himp_inf_le hy)
  · intro h hmem
    rw [himp_eq] at hmem
    have hy := I.lower le_sup_left hmem
    have hxc := I.lower le_sup_right hmem
    by_cases hx : x ∈ I
    · exact hI.toIsProper.top_notMem ((sup_compl_eq_top (x := x)) ▸ Order.Ideal.sup_mem hx hxc)
    · exact h hx hy

/-- The universal value has a minimizing witness, by applying the maximum
principle to the negation. Arbitrary filters need not preserve infinite meets. -/
theorem exists_minimum_truth {α : Type v} {n : ℕ} (φ : BoundedFormula α (n + 1))
    (a : α → BVSet.{u,u} 𝔹) (b : Fin n → BVSet.{u,u} 𝔹) :
    ∃ x : BVSet.{u,u} 𝔹, truth φ a (Fin.snoc b x) = truth φ.all a b := by
  obtain ⟨x, hx⟩ := exists_maximum_truth φ.not a b
  refine ⟨x, ?_⟩
  simp only [truth_ex, truth_not, ← compl_iInf, compl_inj_iff] at hx
  exact hx

omit hI in
theorem accepted_all {α : Type v} {n : ℕ} (φ : BoundedFormula α (n + 1))
    (a : α → BVSet.{u,u} 𝔹) (b : Fin n → BVSet.{u,u} 𝔹) :
    truth φ.all a b ∉ I ↔ ∀ x : BVSet.{u,u} 𝔹, truth φ a (Fin.snoc b x) ∉ I := by
  constructor
  · intro h x hx
    rw [truth_all] at h
    exact h (I.lower (iInf_le _ x) hx)
  · intro h
    obtain ⟨x, hx⟩ := exists_minimum_truth φ a b
    exact hx ▸ h x

def nameSetoid : Setoid (BVSet.{u,u} 𝔹) where
  r x y := (x =ᴮ y) ∉ I
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h₁ h₂ hz => ?_⟩
    · rw [bvEq_refl]
      exact hI.toIsProper.top_notMem
    · rwa [bvEq_symm]
    · exact accepted_meet I h₁ h₂ (I.lower (bvEq_trans x y z) hz)

/-- The universe of names modulo equality accepted by the ultrafilter. -/
def QuotModel := Quotient (nameSetoid I)

def quotientName (x : BVSet.{u,u} 𝔹) : QuotModel I :=
  Quotient.mk (nameSetoid I) x

instance : Nonempty (QuotModel I) := ⟨quotientName I ∅⟩

theorem quotientName_eq (x y : BVSet.{u,u} 𝔹) :
    quotientName I x = quotientName I y ↔ (x =ᴮ y) ∉ I :=
  Quotient.eq

theorem quotientName_surjective : Function.Surjective (quotientName I) := by
  rintro ⟨x⟩
  exact ⟨x, rfl⟩

def quotientMem (x y : QuotModel I) : Prop :=
  Quotient.liftOn₂' x y (fun a b => (a ∈ᴮ b) ∉ I) (by
    intro a b c d hac hbd
    change (a =ᴮ c) ∉ I at hac
    change (b =ᴮ d) ∉ I at hbd
    have step : ∀ a b c d : BVSet.{u,u} 𝔹,
        (a =ᴮ c) ∉ I → (b =ᴮ d) ∉ I → (a ∈ᴮ b) ∉ I → (c ∈ᴮ d) ∉ I := by
      intro a b c d h₁ h₂ hab hcd
      have hcb : (c ∈ᴮ b) ∉ I :=
        fun h => accepted_meet I h₁ hab (I.lower (mem_congr_left a c b) h)
      exact accepted_meet I h₂ hcb (I.lower (mem_congr_right b d c) hcd)
    exact propext ⟨step _ _ _ _ hac hbd,
      step _ _ _ _ (by rwa [bvEq_symm]) (by rwa [bvEq_symm])⟩)

instance quotientStructure : language.Structure (QuotModel I) where
  funMap := fun f _ => nomatch f
  RelMap := fun R ts => match R with
    | Relation.mem => quotientMem I (ts 0) (ts 1)

theorem realizeTerm {α : Type v} {n : ℕ} (t : Term (α ⊕ Fin n))
    (a : α → BVSet.{u,u} 𝔹) (b : Fin n → BVSet.{u,u} 𝔹) :
    t.realize (Sum.elim (quotientName I ∘ a) (quotientName I ∘ b)) =
      quotientName I (evalTerm (Sum.elim a b) t) := by
  cases t with
  | var i => cases i <;> rfl
  | func f => exact nomatch f

/-- Truth lemma for all formulas with free parameters and bound variables. -/
theorem realize_iff_accepted {α : Type v} {n : ℕ} (φ : BoundedFormula α n)
    (a : α → BVSet.{u,u} 𝔹) (b : Fin n → BVSet.{u,u} 𝔹) :
    φ.Realize (quotientName I ∘ a) (quotientName I ∘ b) ↔ truth φ a b ∉ I := by
  induction φ with
  | falsum =>
      rw [truth_falsum]
      exact iff_of_false id (fun h => h I.bot_mem)
  | equal t₁ t₂ =>
      rw [truth_equal, _root_.FirstOrder.Language.BoundedFormula.Realize,
        realizeTerm, realizeTerm, quotientName_eq]
  | rel R ts =>
      cases R
      rw [truth_mem]
      change quotientMem I ((ts 0).realize _) ((ts 1).realize _) ↔ _
      rw [realizeTerm, realizeTerm]
      rfl
  | imp φ ψ ih₁ ih₂ =>
      rw [_root_.FirstOrder.Language.BoundedFormula.realize_imp, truth_imp, accepted_imp,
        ih₁, ih₂]
  | all φ ih =>
      rw [_root_.FirstOrder.Language.BoundedFormula.realize_all, accepted_all]
      constructor
      · intro h x
        apply (ih (Fin.snoc b x)).mp
        rw [Fin.comp_snoc]
        exact h _
      · intro h y
        obtain ⟨x, rfl⟩ := quotientName_surjective I y
        rw [← Fin.comp_snoc]
        exact (ih (Fin.snoc b x)).mpr (h x)

theorem realize_sentence (φ : Sentence) :
    (QuotModel I ⊨ φ) ↔ sentenceTruth.{u,u} (𝔹 := 𝔹) φ ∉ I := by
  let a : Empty → BVSet.{u,u} 𝔹 := fun x => nomatch x
  let b : Fin 0 → BVSet.{u,u} 𝔹 := fun i => Fin.elim0 i
  have h := realize_iff_accepted I φ a b
  have ha : quotientName I ∘ a = (default : Empty → QuotModel I) :=
    funext fun x => nomatch x
  have hb : quotientName I ∘ b = (default : Fin 0 → QuotModel I) :=
    funext fun i => Fin.elim0 i
  rw [ha, hb] at h
  exact h

instance quotient_zfc : QuotModel I ⊨ ZFC.theory where
  realize_of_mem φ h := by
    rw [realize_sentence]
    have heq : sentenceTruth.{u,u} (𝔹 := 𝔹) φ = ⊤ := ZFC.isTrue_of_mem_theory h
    rw [heq]
    exact hI.toIsProper.top_notMem

/-- A Boolean inequality is checked on all prime quotients accepting the
left-hand side. Separation of a principal ideal and filter proves the converse. -/
theorem forces_iff_prime (p v : 𝔹) :
    Forces p v ↔ ∀ J : Order.Ideal 𝔹, J.IsPrime → p ∉ J → v ∉ J := by
  constructor
  · exact fun h J _ hp hv => hp (J.lower h hv)
  · intro h
    by_contra hn
    have hd : Disjoint (Order.PFilter.principal p : Set 𝔹)
        (Order.Ideal.principal v : Set 𝔹) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact hn ((Order.PFilter.mem_principal.mp hx).trans (Order.Ideal.mem_principal.mp hy))
    obtain ⟨J, hJ, hle, hdis⟩ :=
      DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
    have hp : p ∉ J := Set.disjoint_left.mp hdis (Order.PFilter.mem_principal.mpr le_rfl)
    exact h J hJ hp (hle Order.Ideal.mem_principal_self)

theorem forces_iff_quotients (p : 𝔹) (φ : Sentence) :
    Forces p (sentenceTruth.{u,u} φ) ↔
      ∀ J : Order.Ideal 𝔹, ∀ [J.IsPrime], p ∉ J → QuotModel J ⊨ φ := by
  rw [forces_iff_prime]
  exact ⟨fun h J hJ hp => (realize_sentence J φ).mpr (h J hJ hp),
    fun h J hJ hp => (realize_sentence J φ).mp (h J hp)⟩

/-- A *first-order* semantic consequence of ZFC is forced in every
Boolean-valued universe of this size. Ordinary external theorems about a
Lean type or all its subsets do not have this signature. -/
theorem forces_of_models (p : 𝔹) (φ : Sentence)
    (h : ∀ (M : Type (u + 1)) [language.Structure M] [Nonempty M],
      M ⊨ ZFC.theory → M ⊨ φ) :
    Forces p (sentenceTruth.{u,u} φ) :=
  (forces_iff_quotients p φ).mpr fun J _ _ => h (QuotModel J) (quotient_zfc J)

/-- A positive region has at least one accepting quotient. -/
theorem exists_prime_of_pos {p : 𝔹} (hp : p ≠ ⊥) :
    ∃ J : Order.Ideal 𝔹, J.IsPrime ∧ p ∉ J := by
  by_contra h
  apply hp
  apply bot_unique
  apply (forces_iff_prime p ⊥).mpr
  exact fun J hJ hj => (h ⟨J, hJ, hj⟩).elim

/-- Non-vacuity of the quotient interpretation, including truth of any
sentence forced on the prescribed nonzero region. -/
theorem exists_quotient_of_forces {p : 𝔹} (hp : p ≠ ⊥)
    {φ : Sentence} (h : Forces p (sentenceTruth.{u,u} φ)) :
    ∃ (J : Order.Ideal 𝔹) (_ : J.IsPrime), p ∉ J ∧
      (QuotModel J ⊨ ZFC.theory) ∧ QuotModel J ⊨ φ := by
  obtain ⟨J, hJ, hj⟩ := exists_prime_of_pos hp
  exact ⟨J, hJ, hj, quotient_zfc J, (forces_iff_quotients p φ).mp h J hj⟩

/-- The checked-name map on pre-sets in Mathlib's ground universe. -/
def ground (x : PSet.{u}) : QuotModel I :=
  quotientName I (BVSet.check x)

theorem ground_eq_iff (x y : PSet.{u}) :
    ground I x = ground I y ↔ PSet.Equiv x y := by
  unfold ground
  rw [quotientName_eq]
  by_cases h : PSet.Equiv x y
  · rw [check_bvEq_top_of_equiv h]
    exact iff_of_true hI.toIsProper.top_notMem h
  · rw [check_bvEq_bot_of_not_equiv h]
    exact iff_of_false (fun h' => h' I.bot_mem) h

theorem ground_mem_iff (x y : PSet.{u}) :
    quotientMem I (ground I x) (ground I y) ↔ x ∈ y := by
  change (BVSet.check (𝔹 := 𝔹) x ∈ᴮ BVSet.check y) ∉ I ↔ _
  by_cases h : x ∈ y
  · rw [check_mem_top_of_mem h]
    exact iff_of_true hI.toIsProper.top_notMem h
  · rw [check_mem_bot_of_not_mem h]
    exact iff_of_false (fun h' => h' I.bot_mem) h

/-- Bounded set-theoretic formulas agree with the ground interpretation
on checked parameters, even for a non-generic prime quotient. -/
theorem realize_ground_iff {α : Type v} {n : ℕ} {φ : BoundedFormula α n}
    (hφ : BoundedFormula.IsDelta0 φ) (a : α → PSet.{u}) (b : Fin n → PSet.{u}) :
    φ.Realize (ground I ∘ a) (ground I ∘ b) ↔ groundTruth φ a b := by
  change φ.Realize (quotientName I ∘ fun i => BVSet.check (a i))
    (quotientName I ∘ fun i => BVSet.check (b i)) ↔ _
  rw [realize_iff_accepted, truth_check_of_delta0 hφ]
  by_cases h : groundTruth φ a b
  · rw [eq_true h, classicalValue_true]
    exact iff_of_true hI.toIsProper.top_notMem trivial
  · rw [eq_false h, classicalValue_false]
    exact iff_of_false (fun h' => h' I.bot_mem) id

end Michael.Forcing
