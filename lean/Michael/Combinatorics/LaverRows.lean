module

public import Michael.Combinatorics.LaverFusion
public import Michael.Combinatorics.Rows
public import Mathlib.Data.Finset.Powerset

/-!
# Reading finite lists from edges and the uniform row argument of §9

The labels describe decisions on the possible finite sets at an edge.
The bound is chosen before the delay. The later pruning is allowed
below every further extension of the fused tree.
-/

@[expose] public section

open Set

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry}

abbrev Small (s : Node) (e : Entry) :=
  {D : Finset (DigitWord e.m) // D ⊆ e.L ∧ D.card ≤ s.length + 1}

theorem finite_small (s : Node) (e : Entry) : Finite (Small s e) := by
  let f : Small s e → ↥e.L.powerset :=
    fun D => ⟨D.val, Finset.mem_powerset.mpr D.property.1⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (congrArg (fun z : ↥e.L.powerset => z.val) h)

def previous : Node → ℕ
  | [] => 0
  | e :: _ => e.m

def earlierMax : Node → ℕ
  | [] => 0
  | e :: s => max (e.L.sup fun t => Finset.univ.sup t) (earlierMax s)

/-- The row test using only the finite stem and one successor. -/
def passes (s : Node) (e : Entry) (D : Finset (DigitWord e.m)) (a q : B) : Prop :=
  ∀ t ∈ D, ∃ n ≥ previous s, n < e.m ∧ ∃ hn : q n < e.m,
    ∀ k, n ≤ k → ∀ h : k ≤ q n,
      max (earlierMax s) (t ⟨k, lt_of_le_of_lt h hn⟩) ≤ a k

/-- Read a finite list from each retained edge simultaneously. -/
theorem read_edges (R : Laver U)
    (D : ∀ s e, Laver U → Small s e → Prop)
    (down : ∀ s e {S T : Laver U} {a}, S ≤ T → D s e T a → D s e S a)
    (dense : ∀ s ∈ R.nodes, ∀ e (he : e :: s ∈ R.nodes),
      DenseBelow (R.below _ he) (fun T => ∃ a, D s e T a)) :
    ∃ Q, Pure Q R ∧ ∃ u : ∀ s e, Small s e,
      ∀ s ∈ Q.nodes, ∀ e (he : e :: s ∈ Q.nodes),
        DenseBelow (Q.below _ he) (fun T => D s e T (u s e)) := by
  classical
  have pick (s : Node) (e : Entry) :
      ∃ T : Laver U, ∃ a : Small s e, (e :: s ∈ R.nodes → T.stem = e :: s) ∧
        (s ∈ R.nodes → e :: s ∈ R.nodes → DenseBelow T (fun V => D s e V a)) := by
    let zero : Small s e := ⟨∅, Finset.empty_subset _, by simp⟩
    by_cases he : e :: s ∈ R.nodes
    · by_cases hs : s ∈ R.nodes
      · have := finite_small s e
        obtain ⟨T, ht, a, hc⟩ := pure_decision (R.below _ he) (D s e)
          (down s e) (dense s hs e he)
        exact ⟨T, a, fun _ => ht.2, fun _ _ => hc⟩
      · exact ⟨R.below _ he, zero, fun _ => rfl, fun h => (hs h).elim⟩
    · exact ⟨R, zero, fun h => (he h).elim, fun _ h => (he h).elim⟩
  choose T u ht hu using pick
  let F (s : Node) (_ : ℕ) := match s with
    | [] => R
    | e :: t => T t e
  have hf (s : Node) (hs : s ∈ R.nodes) (i : ℕ) : (F s i).stem = s := by
    cases s with
    | nil => exact (R.over _ hs).eq_of_length_le (Nat.zero_le _)
    | cons e t => exact ht t e hs
  obtain ⟨Q, hQ, _, hsub⟩ := fuse R F hf (fun _ => univ) (fun _ _ => U.univ_mem)
  refine ⟨Q, hQ, u, ?_⟩
  intro s hs e he
  exact (hu s e (le_iff.mp hQ.1 hs) (le_iff.mp hQ.1 he)).mono
    (hsub _ he 0 (Nat.zero_lt_succ _))

/-- A bound uniform in the delay for an arbitrary assignment of selectors
to finite stems. -/
theorem uniform_selector (hU : HasProperties U) (S : Node → Selector) :
    ∃ a ∈ MonPlus, ∀ q ∈ BPlus, ∀ s,
      {e : Entry | passes s e ((S s).pick e) a q} ∈ U := by
  choose f _ hf using fun s => hU.selectors (S s)
  obtain ⟨a, ha, hfa⟩ := (BddStar.of_countable (countable_range f)).exists_MonPlus
  refine ⟨a, ha, ?_⟩
  intro q hq s
  obtain ⟨j, hj⟩ := hfa (f s) (mem_range_self s)
  let N := max j (max (earlierMax s) (previous s)) + 1
  apply U.mem_of_superset (hf s q hq N)
  intro e he t ht
  obtain ⟨n, hn, hend, hw⟩ := he t ht
  have hN : max j (max (earlierMax s) (previous s)) < n := hn
  refine ⟨n, by omega, lt_of_le_of_lt (hq n) hend, hend, ?_⟩
  intro k hk hle
  exact max_le ((show earlierMax s ≤ k by omega).trans (ha.2 k))
    ((hw k hk hle).trans (hj k (by omega)))

/-- The dense reading formulation of (9.2): the fused tree and the bound
are fixed before the delay and before passing to an arbitrary subtree. -/
theorem uniform_rows (hU : HasProperties U) (R : Laver U)
    (D : ∀ s e, Laver U → Small s e → Prop)
    (down : ∀ s e {S T : Laver U} {a}, S ≤ T → D s e T a → D s e S a)
    (dense : ∀ s ∈ R.nodes, ∀ e (he : e :: s ∈ R.nodes),
      DenseBelow (R.below _ he) (fun T => ∃ a, D s e T a)) :
    ∃ Q, Pure Q R ∧ ∃ a ∈ MonPlus, ∀ q ∈ BPlus, ∀ V ≤ Q, ∃ P, Pure P V ∧
      ∀ s ∈ P.nodes, ∀ e (he : e :: s ∈ P.nodes),
        DenseBelow (P.below _ he)
          (fun T => ∃ u, D s e T u ∧ passes s e u.val a q) := by
  obtain ⟨Q, hQ, u, hu⟩ := read_edges R D down dense
  let S (s : Node) : Selector := {
    pick := fun e => (u s e).val
    sub := fun e => (u s e).property.1
    bound := ⟨s.length + 2, fun e => Nat.lt_succ_of_le (u s e).property.2⟩ }
  obtain ⟨a, ha, hw⟩ := uniform_selector hU S
  refine ⟨Q, hQ, a, ha, ?_⟩
  intro q hq V hv
  let C (s : Node) := {e : Entry | passes s e ((S s).pick e) a q}
  have hc : ∀ s ∈ V.nodes, C s ∈ U := fun s _ => hw q hq s
  let P := V.prune C hc
  have hp : Pure P V := V.prune_pure C hc
  have hpq := hp.1.trans hv
  refine ⟨P, hp, ?_⟩
  intro s hs e he T ht
  have hle : P.below _ he ≤ Q.below _ (le_iff.mp hpq he) :=
    le_below ((below_le he).trans hpq) _ (List.suffix_refl _)
  obtain ⟨T', ht', hd⟩ := hu s (le_iff.mp hpq hs) e (le_iff.mp hpq he) T (ht.trans hle)
  exact ⟨T', ht', u s e, hd, he.2 s hs.1 e (List.suffix_refl _)⟩

/-- The pruning used to dominate a fixed old function. -/
theorem dominate_edges (hU : HasProperties U) (R : Laver U) (g : B) :
    ∃ Q, Pure Q R ∧ ∀ s ∈ Q.nodes, ∀ e, e :: s ∈ Q.nodes → Dominates g e := by
  let C : Node → Set Entry := fun _ => {e | Dominates (runningMax g) e}
  have hc : ∀ s ∈ R.nodes, C s ∈ U := fun _ _ => hU.domination _ (runningMax_mem_Mon g)
  refine ⟨R.prune C hc, R.prune_pure C hc, ?_⟩
  intro s hs e he
  obtain ⟨t, ht, hdom⟩ := he.2 s hs.1 e (List.suffix_refl _)
  exact ⟨t, ht, fun k => (le_runningMax g k.val).trans (hdom k)⟩

end Michael.Ultra.Laver
