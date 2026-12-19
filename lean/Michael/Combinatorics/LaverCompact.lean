module

public import Michael.Combinatorics.LaverNames
public import Michael.First.Codes

/-!
# Interpreting the finite rows as compact sets (§9)

These statements are internal mathematical facts about arbitrary input
streams in the ambient universe. A branch is tested by all its finite
prefixes. Membership never requires that an infinite branch has previously
appeared in a smaller universe. The Boolean formulas governing the finite
data are in `LaverGlobal` and `LaverNames`.
-/

@[expose] public section

open Set

namespace Michael.Ultra.Laver

structure Stream where
  x : ℕ → Entry
  inc : StrictMono (fun i => (x i).m)

namespace Stream

variable (S : Stream)

def past : ℕ → Node
  | 0 => []
  | n + 1 => S.x n :: past n

theorem past_length (n : ℕ) : (S.past n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [past, List.length_cons, ih]

def cuts : ℕ → ℕ
  | 0 => 0
  | n + 1 => (S.x n).m

def rows : Rows where
  cut := S.cuts
  zero := rfl
  inc := strictMono_nat_of_lt_succ (by
    intro i
    cases i with
    | zero => exact (S.x 0).pos
    | succ n => exact S.inc (Nat.lt_succ_self n))
  L i := (S.x i).L
  ne i := (S.x i).ne
  mono i := (S.x i).mono

theorem previous_eq (i : ℕ) : previous (S.past i) = S.rows.cut i := by
  cases i <;> rfl

theorem earlierMax_eq (i : ℕ) : earlierMax (S.past i) = S.rows.M i := by
  classical
  induction i with
  | zero => simp [past, earlierMax, Rows.M]
  | succ i ih =>
    rw [past, earlierMax, ih]
    simp only [Rows.M, Finset.range_add_one, Finset.sup_insert]
    rfl

theorem passes_iff (i : ℕ) (D : Finset (DigitWord (S.x i).m)) (a q : B) :
    passes (S.past i) (S.x i) D a q ↔ S.rows.P i D a q := by
  unfold passes
  rw [S.previous_eq, S.earlierMax_eq]
  rfl

/-- The compactum is exactly the set of branches through the tree of its
finite outputs. Only finite outputs are quantified in the right hand side. -/
theorem mem_K_iff (y : B) :
    y ∈ S.rows.K ↔ ∀ n, ∃ p : S.rows.Choices, ∀ k < n, S.rows.phi p k = y k := by
  constructor
  · rintro ⟨p, rfl⟩ _
    exact ⟨p, fun _ _ => rfl⟩
  · intro h
    by_contra hn
    obtain ⟨n, hsub⟩ := First.prefix_nhds
      (S.rows.K_compact.isClosed.isOpen_compl.mem_nhds hn)
    obtain ⟨p, hp⟩ := h n
    exact (hsub (S.rows.phi p) hp) (Set.mem_range_self p)

/-- The n-th prefix can be computed from n rows. -/
theorem output_prefix (p r : S.rows.Choices) {n : ℕ} (h : ∀ i < n, p i = r i) :
    ∀ k < S.rows.cut n, S.rows.phi p k = S.rows.phi r k := by
  intro k hk
  have agree (l : ℕ) (hl : l ≤ k) : S.rows.raw p l = S.rows.raw r l := by
    unfold Rows.raw
    rw [h (S.rows.row l) (S.rows.row_lt_of_lt (lt_of_le_of_lt hl hk))]
  apply le_antisymm
  · apply runningMax_le
    intro l hl
    rw [agree l hl]
    exact le_runningMax_of_le _ hl
  · apply runningMax_le
    intro l hl
    rw [← agree l hl]
    exact le_runningMax_of_le _ hl

theorem compactum : S.rows.K.Nonempty ∧ IsCompact S.rows.K ∧ S.rows.K ⊆ Mon :=
  ⟨S.rows.K_nonempty, S.rows.K_compact, S.rows.K_subset_Mon⟩

theorem dominates (g : B) (h : ∃ N, ∀ i ≥ N, Dominates g (S.x i)) :
    ∃ y ∈ S.rows.K, LeStar g y := by
  obtain ⟨N, hN⟩ := h
  exact S.rows.K_dominates g (i₀ := N) hN

abbrev Lists := ∀ i, FiniteList i (S.x i)

/-- A single list sequence and one bound serve an entire set of delays.
Membership of the branch in a list is used only at its own row. -/
theorem slow_choice (p : S.rows.Choices) (D : S.Lists)
    (hp : ∀ i, (p i).val ∈ (D i).val) {a : B} {delays : Set B}
    (h : ∀ q ∈ delays, ∃ N, ∀ i ≥ N, passes (S.past i) (S.x i) (D i).val a q) :
    ∀ q ∈ delays, G (S.rows.phi p) a q := by
  intro q hq
  obtain ⟨N, hN⟩ := h q hq
  exact S.rows.G_phi p (D := fun i => (D i).val) hp (i₀ := N)
    (fun i hi => (S.passes_iff _ _ _ _).mp (hN i hi))

/-- The transfer step after a later Laver extension. The family `lists`
is explicit to distinguish the earlier lists from arbitrary later lists.
The two premises are the finite row assertion and capture of choices,
respectively. The conclusion concerns every branch of the interpreted
compactum, including branches specified solely by their finite prefixes. -/
theorem slow_branches (lists : Set S.Lists) (bounds delays : Set B)
    (uniform : ∀ D ∈ lists, ∃ a ∈ bounds, ∀ q ∈ delays, ∃ N, ∀ i ≥ N,
      passes (S.past i) (S.x i) (D i).val a q)
    (capture : ∀ p : S.rows.Choices, ∃ D ∈ lists, ∀ i, (p i).val ∈ (D i).val) :
    ∀ y ∈ S.rows.K, ∃ a ∈ bounds, ∀ q ∈ delays, G y a q := by
  intro y hy
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨D, hD, hp⟩ := capture p
  obtain ⟨a, ha, hu⟩ := uniform D hD
  exact ⟨a, ha, S.slow_choice p D hp hu⟩

end Stream
end Michael.Ultra.Laver
