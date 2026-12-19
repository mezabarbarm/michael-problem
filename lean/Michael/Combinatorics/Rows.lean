module

public import Michael.Combinatorics.Cross
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.WellFounded
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Lattice

/-!
# The compactum built from finite rows (§9)

The left endpoint `cut i` is the previous length in the article. Thus
`cut 0 = 0`, `cut (i+1) = mᵢ`. All statements in this file concern one
sequence of finite rows. They do not assume the existence of generics.
-/

@[expose] public section

namespace Michael

structure Rows where
  cut : B
  zero : cut 0 = 0
  inc : StrictMono cut
  L : ∀ i : ℕ, Finset (Fin (cut (i + 1)) → ℕ)
  ne : ∀ i, (L i).Nonempty
  mono : ∀ i, ∀ t ∈ L i, Monotone t

namespace Rows

variable (R : Rows)

abbrev Choices := ∀ i, ↥(R.L i)

theorem hasRow (k : ℕ) : ∃ i, k < R.cut (i + 1) :=
  ⟨k, R.inc.le_apply⟩

def row (k : ℕ) := Nat.find (R.hasRow k)

theorem row_lt (k : ℕ) : k < R.cut (R.row k + 1) :=
  Nat.find_spec (R.hasRow k)

theorem le_row {i k : ℕ} (h : R.cut i ≤ k) : i ≤ R.row k := by
  by_contra he
  have h' : R.row k + 1 ≤ i := Nat.lt_of_not_ge he
  exact (R.row_lt k).not_ge ((R.inc.monotone h').trans h)

theorem row_eq {i k : ℕ} (h : R.cut i ≤ k) (h' : k < R.cut (i + 1)) :
    R.row k = i :=
  le_antisymm (Nat.find_min' (R.hasRow k) h') (R.le_row h)

theorem row_lt_of_lt {i k : ℕ} (h : k < R.cut i) : R.row k < i := by
  cases i with
  | zero => rw [R.zero] at h; exact (Nat.not_lt_zero _ h).elim
  | succ i => exact Nat.lt_succ_of_le (Nat.find_min' (R.hasRow k) h)

/-- Glue the appropriate half-open interval of every selected word. -/
def raw (p : R.Choices) : B := fun k => (p (R.row k)).val ⟨k, R.row_lt k⟩

theorem raw_eq (p : R.Choices) {i k : ℕ} (h : R.cut i ≤ k)
    (h' : k < R.cut (i + 1)) : R.raw p k = (p i).val ⟨k, h'⟩ := by
  have he := R.row_eq h h'
  subst i
  rfl

def phi (p : R.Choices) : B := runningMax (R.raw p)

def K : Set B := Set.range R.phi

theorem K_nonempty : R.K.Nonempty := by
  choose t ht using R.ne
  let p : R.Choices := fun i => ⟨t i, ht i⟩
  exact ⟨R.phi p, Set.mem_range_self p⟩

theorem K_subset_Mon : R.K ⊆ Mon := by
  rintro _ ⟨p, rfl⟩
  exact runningMax_mem_Mon _

theorem continuous_phi : Continuous R.phi := by
  let : ContinuousSup ℕ := ⟨continuous_of_discreteTopology⟩
  apply continuous_pi
  intro k
  refine Continuous.finset_sup_apply (s := Finset.range (k + 1))
    (f := fun l p => R.raw p l) ?_
  intro l _
  have eval : Continuous (fun p : R.Choices => (p (R.row l)).val) :=
    (continuous_apply (R.row l)).subtype_val
  exact (continuous_apply (⟨l, R.row_lt l⟩ : Fin _)).comp eval

theorem K_compact : IsCompact R.K :=
  isCompact_range R.continuous_phi

/-- If every late row admits a dominating word, one single choice
dominates the function on the entire tail. -/
theorem K_dominates (g : B) {i₀ : ℕ}
    (h : ∀ i ≥ i₀, ∃ t ∈ R.L i, ∀ k, g k.val ≤ t k) :
    ∃ y ∈ R.K, LeStar g y := by
  have sel (i : ℕ) : ∃ t ∈ R.L i, i₀ ≤ i → ∀ k, g k.val ≤ t k := by
    by_cases hi : i₀ ≤ i
    · obtain ⟨t, ht, ht'⟩ := h i hi
      exact ⟨t, ht, fun _ => ht'⟩
    · obtain ⟨t, ht⟩ := R.ne i
      exact ⟨t, ht, fun h' => (hi h').elim⟩
  choose t ht hg using sel
  let p : R.Choices := fun i => ⟨t i, ht i⟩
  refine ⟨R.phi p, Set.mem_range_self _, R.cut i₀, ?_⟩
  intro k hk
  exact (hg (R.row k) (R.le_row hk) ⟨k, R.row_lt k⟩).trans (le_runningMax (R.raw p) k)

/-- Maximum over all digits of all preceding rows. -/
def M (i : ℕ) : ℕ :=
  (Finset.range i).sup fun j => (R.L j).sup fun t => Finset.univ.sup t

theorem raw_le_M (p : R.Choices) {i k : ℕ} (h : k < R.cut i) : R.raw p k ≤ R.M i := by
  refine Finset.le_sup_of_le (Finset.mem_range.mpr (R.row_lt_of_lt h)) ?_
  refine Finset.le_sup_of_le (p (R.row k)).property ?_
  exact Finset.le_sup (f := (p (R.row k)).val) (Finset.mem_univ (⟨k, R.row_lt k⟩ : Fin _))

theorem phi_le (p : R.Choices) {i k : ℕ}
    (h' : k < R.cut (i + 1)) :
    R.phi p k ≤ max (R.M i) ((p i).val ⟨k, h'⟩) := by
  apply runningMax_le
  intro l hl
  rcases lt_or_ge l (R.cut i) with he | he
  · exact (R.raw_le_M p he).trans (le_max_left _ _)
  · rw [R.raw_eq p he (lt_of_le_of_lt hl h')]
    exact (R.mono i _ (p i).property (show (⟨l, _⟩ : Fin _) ≤ ⟨k, h'⟩ from hl)).trans
      (le_max_right _ _)

/-- The finite row test of §9. -/
def P (i : ℕ) (D : Finset (Fin (R.cut (i + 1)) → ℕ)) (a q : B) : Prop :=
  ∀ t ∈ D, ∃ n ≥ R.cut i, n < R.cut (i + 1) ∧ ∃ hn : q n < R.cut (i + 1),
    ∀ k, n ≤ k → ∀ h : k ≤ q n,
      max (R.M i) (t ⟨k, lt_of_le_of_lt h hn⟩) ≤ a k

/-- A selector test past the previous row and its maximum implies the row test. -/
theorem P_of_W {i N : ℕ} {D : Finset (Fin (R.cut (i + 1)) → ℕ)} {a q f : B}
    (ha : a ∈ BPlus) (hq : q ∈ BPlus) (hf : ∀ k ≥ N, f k ≤ a k)
    (hM : R.M i ≤ N) (hc : R.cut i ≤ N) (hW : ∀ t ∈ D, W t f q N) :
    R.P i D a q := by
  intro t ht
  obtain ⟨n, hn, he, h⟩ := hW t ht
  refine ⟨n, hc.trans hn, lt_of_le_of_lt (hq n) he, he, ?_⟩
  intro k hk hl
  have hnk := hn.trans hk
  exact max_le ((hM.trans hnk).trans (ha k)) ((h k hk hl).trans (hf k hnk))

/-- Any choice through the given subfamilies yields the required infinitely
many intervals. The cutoff for the successful rows may depend on `q`. -/
theorem G_phi (p : R.Choices) {D : ∀ i, Finset (Fin (R.cut (i + 1)) → ℕ)}
    (hp : ∀ i, (p i).val ∈ D i) {a q : B} {i₀ : ℕ}
    (h : ∀ i ≥ i₀, R.P i (D i) a q) : G (R.phi p) a q := by
  intro N
  let i := max N i₀
  obtain ⟨n, hn, _, he, htest⟩ := h i (le_max_right _ _) _ (hp i)
  have hNi : N ≤ i := le_max_left _ _
  refine ⟨n, hNi.trans (R.inc.le_apply.trans hn), ?_⟩
  intro k hk hl
  exact (R.phi_le p (lt_of_le_of_lt hl he)).trans (htest k hk hl)

end Rows
end Michael
