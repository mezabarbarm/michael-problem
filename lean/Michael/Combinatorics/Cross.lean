module

public import Michael.Combinatorics

/-!
# Simultaneous choice of intervals (§8, Lemma `cross`)

Finite lists of requests are represented by their ranges. This proof codes
the open cover by finite prefixes, so no topology import is required.
It works for arbitrary requests and delays, even without monotonicity.
-/

@[expose] public section

namespace Michael

/-- A single successful interval, with lower cutoff `N`. -/
def Window (x f q : B) (N : ℕ) : Prop :=
  ∃ n ≥ N, ∀ k, n ≤ k → k ≤ q n → x k ≤ f k

/-- The finite-word predicate of §8. The inequality bounding the final
index is also used to evaluate the word. -/
def W {m : ℕ} (t : Fin m → ℕ) (f q : B) (N : ℕ) : Prop :=
  ∃ n ≥ N, ∃ hn : q n < m, ∀ k, n ≤ k → ∀ h : k ≤ q n,
    t ⟨k, lt_of_le_of_lt h hn⟩ ≤ f k

theorem W.mono {m N N' : ℕ} {t : Fin m → ℕ} {f f' q q' : B}
    (hw : W t f q N) (hN : N' ≤ N) (hq : q' ≤ q)
    (hf : ∀ k ≥ N, f k ≤ f' k) : W t f' q' N' := by
  obtain ⟨n, hn, he, ht⟩ := hw
  exact ⟨n, hN.trans hn, lt_of_le_of_lt (hq n) he, fun k hkn hk =>
    (ht k hkn (hk.trans (hq n))).trans (hf k (hn.trans hkn))⟩

/-- Pick one representative of each feasible finite certificate. -/
private theorem countable_windows (b : B) (q : B → B) (N : B → ℕ) :
    ∃ C : Set B, C.Countable ∧
      ∀ x : B, ∃ f ∈ C, f ∈ MonPlus ∧ LeStar b f ∧ Window x f (q f) (N f) := by
  let Word := Σ m : ℕ, Fin m → ℕ
  let P (u : Word) (f : B) := f ∈ MonPlus ∧ LeStar b f ∧ W u.2 f (q f) (N f)
  have chooseOne (u : Word) : ∃ f, (∃ g, P u g) → P u f := by
    by_cases h : ∃ g, P u g
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, fun _ => hg⟩
    · exact ⟨b, fun he => False.elim (h he)⟩
  choose c hc using chooseOne
  refine ⟨Set.range c, Set.countable_range c, ?_⟩
  intro x
  let v : B := fun k => max k (max (b k) (x k))
  let f := runningMax v
  have hv : ∀ k, max k (max (b k) (x k)) ≤ f k := le_runningMax v
  let u : Word := ⟨q f (N f) + 1, fun k => x k.val⟩
  have hu : P u f := by
    refine ⟨⟨runningMax_mem_Mon v, fun k => (le_max_left _ _).trans (hv k)⟩,
      LeStar.of_le (fun k => ?_), N f, le_rfl, Nat.lt_succ_self _, ?_⟩
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (hv k))
    · intro k _ _
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (hv k))
  obtain ⟨hm, hb, n, hn, _, ht⟩ := hc u ⟨f, hu⟩
  exact ⟨c u, Set.mem_range_self _, hm, hb, n, hn, ht⟩

/-- Lemma `cross`. The induction draws the first countable subcover, calls
itself with a common bound for the requests of that subcover, then chooses
the first function after the others have already been fixed. -/
theorem cross {ι : Type*} (s : Finset ι) (b : B) (requests : ι → B → Finset B)
    (q : ι → B → B) (N : ι → B → ℕ) :
    ∃ f : ι → B, (∀ i ∈ s, f i ∈ MonPlus ∧ LeStar b (f i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ g ∈ requests j (f j),
        Window g (f i) (q i (f i)) (N i (f i)) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨fun _ => b, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hc, hcover⟩ := countable_windows b (q i) (N i)
    let H := ⋃ f ∈ C, (requests i f : Set B)
    have hH : H.Countable := hc.biUnion fun f _ => (requests i f).countable_toSet
    obtain ⟨b', hb'⟩ := BddStar.of_countable (hH.insert b)
    obtain ⟨f, hf, hcross⟩ := ih b'
    let x : B := fun k => s.sup fun j => (requests j (f j)).sup fun g => g k
    obtain ⟨u, hu, hm, hb, n, hn, htest⟩ := hcover x
    let F : ι → B := fun j => if j = i then u else f j
    have hFi : F i = u := by simp [F]
    have other (j : ι) (hj : j ∈ s) : F j = f j :=
      by simp [F, show j ≠ i from fun he => hi (he ▸ hj)]
    refine ⟨F, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hFi]
        exact ⟨hm, hb⟩
      · rw [other j hj]
        exact ⟨(hf j hj).1, (hb' b (Set.mem_insert _ _)).trans (hf j hj).2⟩
    · intro j hj l hl hjl
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · have hls := (Finset.mem_insert.mp hl).resolve_left (Ne.symm hjl)
        rw [hFi, other l hls]
        intro g hg
        refine ⟨n, hn, ?_⟩
        intro k hk hq
        have hle : g k ≤ x k :=
          Finset.le_sup_of_le hls (Finset.le_sup (f := fun g : B => g k) hg)
        exact hle.trans (htest k hk hq)
      · rw [other j hjS]
        rcases Finset.mem_insert.mp hl with rfl | hl
        · rw [hFi]
          intro g hg
          have hgH : g ∈ H := Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, hg⟩⟩
          have hgf := (hb' g (Set.mem_insert_of_mem b hgH)).trans (hf j hjS).2
          exact hgf.G _ _
        · rw [other l hl]
          exact hcross j hjS l hl hjl

end Michael
