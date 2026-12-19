module

public import BooleanValuedAnalysis.SetTheory.ZFC.Transfer
public import BooleanValuedAnalysis.SetTheory.Delta0

/-!
# Boolean forcing and normalized coordinate names

We use a complete Boolean algebra and the Boolean truth values of the
set-theoretic first-order language. Positive conditions are nonzero values.
The source of the semantics and the exact port are recorded in vendor/BVA.

The final result is a set-sized supply of names for an iterand. A name
that is a member only on the prefix region p is extended by a fixed total
member off p, then represented by a mixture of children of the iterand.
This addresses the name-size issue at the beginning of Appendix A.
No iteration, generic extension or theorem about Michael spaces is assumed.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory

namespace Michael.Forcing

universe u v

variable {𝔹 : Type u} [CompleteBooleanAlgebra 𝔹]

/-- For Boolean truth values, strengthening corresponds to going down.
The zero region is permitted algebraically and excluded in density tests. -/
def Forces (p φ : 𝔹) : Prop := p ≤ φ

theorem Forces.mono {p q φ : 𝔹} (h : Forces p φ) (hq : q ≤ p) : Forces q φ :=
  hq.trans h

theorem forces_iff_dense {p φ : 𝔹} :
    Forces p φ ↔ ∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ Forces r φ := by
  constructor
  · exact fun h q hq hpos => ⟨q, le_rfl, hpos, h.mono hq⟩
  · intro h
    have hbot : p ⊓ φᶜ = ⊥ := by
      by_contra hn
      obtain ⟨r, hr, hne, hf⟩ := h (p ⊓ φᶜ) inf_le_left hn
      apply hne
      exact bot_unique ((le_inf (show r ≤ φ from hf)
        (hr.trans inf_le_right)).trans_eq inf_compl_eq_bot)
    show p ≤ φ
    calc
      p = (p ⊓ φ) ⊔ (p ⊓ φᶜ) := sup_inf_inf_compl.symm
      _ ≤ φ := sup_le inf_le_right (hbot.le.trans bot_le)

/-- Every positive Boolean region has a positive subregion deciding φ. -/
theorem exists_decision {p : 𝔹} (hp : p ≠ ⊥) (φ : 𝔹) :
    ∃ q ≤ p, q ≠ ⊥ ∧ (Forces q φ ∨ Forces q φᶜ) := by
  by_cases h : p ⊓ φ = ⊥
  · have heq : p ⊓ φᶜ = p := by
      simpa only [h, bot_sup_eq] using (sup_inf_inf_compl (x := p) (y := φ))
    exact ⟨p, le_rfl, hp, Or.inr (heq.ge.trans inf_le_right)⟩
  · exact ⟨p ⊓ φ, inf_le_left, h, Or.inl inf_le_right⟩

theorem forces_zfc (p : 𝔹) {φ : Sentence} (h : φ ∈ ZFC.theory) :
    Forces p (sentenceTruth.{u,u} φ) := by
  have heq : sentenceTruth.{u,u} (𝔹 := 𝔹) φ = ⊤ := ZFC.isTrue_of_mem_theory h
  exact le_top.trans_eq heq.symm

/-- Transfer applies to derivations in the specified object theory. -/
theorem forces_provable (p : 𝔹) {φ : Sentence} (h : Theory.Provable ZFC.theory φ) :
    Forces p (sentenceTruth.{u,u} φ) := by
  have heq : sentenceTruth.{u,u} (𝔹 := 𝔹) φ = ⊤ := ZFC.transfer h
  exact le_top.trans_eq heq.symm

/-- A witness for an existential sentence with parameters on the same
Boolean region. No strengthening is required. -/
theorem forces_ex_iff {α : Type v} {n : ℕ} (p : 𝔹)
    (φ : BoundedFormula α (n + 1)) (a : α → BVSet.{u,u} 𝔹)
    (b : Fin n → BVSet.{u,u} 𝔹) :
    Forces p (truth φ.ex a b) ↔
      ∃ x : BVSet.{u,u} 𝔹, Forces p (truth φ a (Fin.snoc b x)) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_maximum_truth φ a b
    exact ⟨x, hx.symm ▸ h⟩
  · rintro ⟨x, hx⟩
    rw [truth_ex]
    exact (show p ≤ truth φ a (Fin.snoc b x) from hx).trans
      (le_iSup (fun y => truth φ a (Fin.snoc b y)) x)

/-- Only bounded formulas with checked parameters are handled here.
In particular the statement does not assert absoluteness of power sets. -/
theorem forces_check_iff {α : Type v} {n : ℕ} {p : 𝔹} (hp : p ≠ ⊥)
    {φ : BoundedFormula α n} (hφ : BoundedFormula.IsDelta0 φ)
    (a : α → PSet.{u}) (b : Fin n → PSet.{u}) :
    Forces p (truth φ (fun i => BVSet.check (a i)) (fun i => BVSet.check (b i))) ↔
      groundTruth φ a b := by
  rw [truth_check_of_delta0 hφ]
  by_cases h : groundTruth φ a b
  · rw [eq_true h, classicalValue_true]
    exact iff_of_true le_top trivial
  · rw [eq_false h, classicalValue_false]
    exact iff_of_false (fun hf => hp (bot_unique hf)) id

/-- A Boolean equality allows substitution into any extensional predicate
on the entire region where the two names agree. -/
theorem subst_iff {p : 𝔹} {x y : BVSet.{u,u} 𝔹} (h : Forces p (x =ᴮ y))
    {φ : BVSet.{u,u} 𝔹 → 𝔹} (he : Extensional φ) :
    Forces p (φ x) ↔ Forces p (φ y) := by
  constructor
  · exact fun hx => (le_inf h hx).trans (he x y)
  · intro hy
    rw [bvEq_symm x y] at h
    exact (le_inf h hy).trans (he y x)

/-- Totalize a locally typed coordinate using a default, typically the top
element of the iterand. -/
theorem totalize {p : 𝔹} {x d Q : BVSet.{u,u} 𝔹}
    (hx : Forces p (x ∈ᴮ Q)) (hd : (d ∈ᴮ Q) = ⊤) :
    ∃ y : BVSet.{u,u} 𝔹, (y ∈ᴮ Q) = ⊤ ∧ Forces p (y =ᴮ x) ∧ Forces pᶜ (y =ᴮ d) := by
  let a : ULift.{u} Bool → 𝔹 := fun i => if i.down then p else pᶜ
  let τ : ULift.{u} Bool → BVSet.{u,u} 𝔹 := fun i => if i.down then x else d
  have hdis : ∀ i j, i ≠ j → a i ⊓ a j = ⊥ := by
    rintro ⟨i⟩ ⟨j⟩ h
    cases i <;> cases j <;> simp_all only [a, Bool.false_eq_true, ↓reduceIte,
      inf_compl_self, compl_inf_self, ne_eq, not_true_eq_false]
  obtain ⟨y, hy⟩ := exists_mixture a τ (coefficients_compatible_of_pairwise_disjoint a τ hdis)
  have h1 : p ≤ (y =ᴮ x) := hy ⟨true⟩
  have h0 : pᶜ ≤ (y =ᴮ d) := hy ⟨false⟩
  refine ⟨y, top_unique ?_, h1, h0⟩
  rw [← sup_compl_eq_top (x := p)]
  exact sup_le ((subst_iff h1 (extensional_mem_left Q)).mpr hx)
    ((subst_iff h0 (extensional_mem_left Q)).mpr (le_top.trans_eq hd.symm))

/-- Codes for total members of Q, all in the same small universe as the
algebra. Raw Boolean names themselves live one universe higher. -/
abbrev MemberCode (Q : BVSet.{u,u} 𝔹) : Type u :=
  {a : Q.Index → 𝔹 // (mixture a Q.child ∈ᴮ Q) = ⊤}

def decode {Q : BVSet.{u,u} 𝔹} (c : MemberCode Q) : BVSet.{u,u} 𝔹 :=
  mixture c.val Q.child

/-- Every total member is top-equal to a mixture of Q's own immediate
children. The weights need not be disjoint. -/
theorem code_total {Q y : BVSet.{u,u} 𝔹} (hy : (y ∈ᴮ Q) = ⊤) :
    ∃ c : MemberCode Q, (decode c =ᴮ y) = ⊤ := by
  let a : Q.Index → 𝔹 := fun i => Q.weight i ⊓ (y =ᴮ Q.child i)
  have htop : (⨆ i, a i) = ⊤ := by
    change (⨆ i, Q.weight i ⊓ (y =ᴮ Q.child i)) = ⊤
    cases Q
    exact hy
  have hcomp : ∀ i j, a i ⊓ a j ≤ (Q.child i =ᴮ Q.child j) := by
    intro i j
    exact (inf_le_inf (show a i ≤ _ from inf_le_right)
      (show a j ≤ _ from inf_le_right)).trans (bvEq_subst_left y _ _)
  have heq : (mixture a Q.child =ᴮ y) = ⊤ := by
    apply top_unique
    rw [← htop]
    apply iSup_le
    intro i
    have hm := coefficient_le_bvEq_mixture a Q.child hcomp i
    have hi : a i ≤ (Q.child i =ᴮ y) := by rw [bvEq_symm]; exact inf_le_right
    exact (le_inf hm hi).trans (bvEq_trans _ _ _)
  have hmem : (mixture a Q.child ∈ᴮ Q) = ⊤ :=
    (mem_eq_of_topEq_left (z := Q) heq).trans hy
  exact ⟨⟨a, hmem⟩, heq⟩

/-- A set of codes suffices even for names typed only under their prefix.
The code also gives the default off that prefix, where the original name
had no restriction on its value or its rank. -/
theorem normalize_coordinate {p : 𝔹} {x d Q : BVSet.{u,u} 𝔹}
    (hx : Forces p (x ∈ᴮ Q)) (hd : (d ∈ᴮ Q) = ⊤) :
    ∃ c : MemberCode Q, (decode c ∈ᴮ Q) = ⊤ ∧
      Forces p (decode c =ᴮ x) ∧ Forces pᶜ (decode c =ᴮ d) := by
  obtain ⟨y, hy, hx', hd'⟩ := totalize hx hd
  obtain ⟨c, hc⟩ := code_total hy
  refine ⟨c, c.property, ?_, ?_⟩
  · rw [bvEq_eq_of_topEq_left (x := decode c) (x' := y) hc]
    exact hx'
  · rw [bvEq_eq_of_topEq_left (x := decode c) (x' := y) hc]
    exact hd'

end Michael.Forcing
