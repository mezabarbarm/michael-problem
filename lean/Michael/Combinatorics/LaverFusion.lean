module

public import Michael.Combinatorics.LaverDecision
public import Mathlib.Data.List.Infix

/-!
# Simultaneous fusion of pure refinements

The tree at a node respects finitely many requests from each ancestor.
There are finitely many ancestors, so at that node the successor sets
can be intersected in the ultrafilter before pruning the original tree.
-/

@[expose] public section

open Set Filter

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry}

theorem long_node (R : Laver U) (n : ℕ) : ∃ s ∈ R.nodes, n ≤ s.length := by
  induction n with
  | zero => exact ⟨R.stem, R.root, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨s, hs, hn⟩ := ih
    obtain ⟨e, he⟩ := Ultrafilter.nonempty_of_mem (R.split s hs)
    exact ⟨e :: s, he, Nat.succ_le_succ hn⟩

/-- Intersection of the successor requirements of the finitely many
trees whose stems are ancestors of the current node. -/
def keep (T : Node → ℕ → Laver U) (s : Node) : Set Entry :=
  {e | ∀ t : Node, t <:+ s → ∀ i < t.length,
    s ∈ (T t i).nodes → e :: s ∈ (T t i).nodes}

theorem keep_mem (T : Node → ℕ → Laver U) (s : Node) : keep T s ∈ U := by
  classical
  have hfin : {t : Node | t <:+ s}.Finite := by
    refine (s.tails.toFinset.finite_toSet).subset ?_
    exact fun t ht => List.mem_toFinset.mpr ((List.mem_tails _ _).mpr ht)
  change ∀ᶠ e in (U : Filter Entry), ∀ t ∈ {t : Node | t <:+ s},
    ∀ i ∈ {i : ℕ | i < t.length}, s ∈ (T t i).nodes → e :: s ∈ (T t i).nodes
  apply (eventually_all_finite hfin).mpr
  intro t _
  apply (eventually_all_finite (finite_lt_nat t.length)).mpr
  intro i _
  by_cases hs : s ∈ (T t i).nodes
  · exact Filter.Eventually.mono
      (show ∀ᶠ e in (U : Filter Entry), e :: s ∈ (T t i).nodes from (T t i).split s hs)
      (fun _ h _ => h)
  · exact Eventually.of_forall fun _ h => (hs h).elim

/-- A fusion preserving an independently prescribed ultrafilter-large
set of edges at each node and all decisions from ancestor trees. -/
theorem fuse (R : Laver U) (T : Node → ℕ → Laver U)
    (ht : ∀ s ∈ R.nodes, ∀ i, (T s i).stem = s)
    (C : Node → Set Entry) (hc : ∀ s ∈ R.nodes, C s ∈ U) :
    ∃ Q, Pure Q R ∧
      (∀ s ∈ Q.nodes, ∀ e, e :: s ∈ Q.nodes → e ∈ C s) ∧
      ∀ s (hs : s ∈ Q.nodes), ∀ i < s.length, Q.below s hs ≤ T s i := by
  let B := fun s => C s ∩ keep T s
  have hb (s : Node) (hs : s ∈ R.nodes) := U.inter_mem (hc s hs) (keep_mem T s)
  let Q := R.prune B hb
  have hqr : Pure Q R := R.prune_pure B hb
  have edge (s : Node) (hs : s ∈ Q.nodes) (e : Entry) (he : e :: s ∈ Q.nodes) :
      e ∈ B s := he.2 s hs.1 e (List.suffix_refl _)
  refine ⟨Q, hqr, fun s hs e he => (edge s hs e he).1, ?_⟩
  intro t ht' i hi
  have htT : t ∈ (T t i).nodes := by
    have heq := ht t ht'.1 i
    have mem := (T t i).root
    rw [heq] at mem
    exact mem
  have aux : ∀ s ∈ Q.nodes, t <:+ s → s ∈ (T t i).nodes := by
    refine step Q ?_ ?_
    · intro hs
      exact hs.eq_of_length_le (Q.over _ ht').length_le ▸ htT
    · intro s hs e he ih hte
      rcases List.suffix_cons_iff.mp hte with eq | hpre
      · exact eq ▸ htT
      · exact (edge s hs e he).2 t hpre i hi (ih hpre)
  exact le_iff.mpr fun s hs => aux s hs.1 hs.2

/-- Coherence of dense decisions follows from compatibility of conditions
with identical stem. -/
theorem same_color {F : Type*} (D : Laver U → F → Prop)
    (down : ∀ {S T : Laver U} {a}, S ≤ T → D T a → D S a)
    (unique : ∀ {S a b}, D S a → D S b → a = b)
    {P Q : Laver U} (he : P.stem = Q.stem) {a b : F}
    (hp : DenseBelow P (fun T => D T a)) (hq : DenseBelow Q (fun T => D T b)) :
    a = b := by
  obtain ⟨R, hr, hr'⟩ := pair he
  obtain ⟨S, hs, ha⟩ := hp R hr.1
  obtain ⟨T, ht, hb⟩ := hq S (hs.trans hr'.1)
  exact unique (down ht ha) hb

universe u
variable {F : ℕ → Type u} [∀ i, Finite (F i)]

/-- Use Theorem 8.1(3) to thin the successor labels. A coordinate can
change only at a prescribed finite set of nodes. -/
theorem thin_labels (hU : HasProperties.{u} U) (R : Laver U)
    (T : Node → ℕ → Laver U) (ht : ∀ s ∈ R.nodes, ∀ i, (T s i).stem = s)
    (v : Node → ∀ i, F i)
    (stable : ∀ s ∈ R.nodes, ∀ i, {e : Entry | v (e :: s) i = v s i} ∈ U)
    (w : B) (hw : ∀ i, 0 < w i) (hwt : Tendsto w atTop atTop) :
    ∃ Q, Pure Q R ∧
      (∀ s (hs : s ∈ Q.nodes), ∀ i < s.length, Q.below s hs ≤ T s i) ∧
      ∀ i, ((fun s => v s i) '' Q.nodes).ncard ≤ w i := by
  classical
  let d : B := fun i => Nat.sqrt (w i)
  have hd : ∀ i, 0 < d i := fun i => Nat.sqrt_pos.mpr (hw i)
  have hdt : Tendsto d atTop atTop := Second.tendsto_sqrt hwt
  obtain ⟨node, hn⟩ := exists_surjective_nat Node
  choose j hj using hn
  choose E hE hsize using fun s : Node =>
    hU.laver F (fun e => v (e :: s)) d hd hdt
  let agree (s : Node) := {e : Entry | ∀ i, d i ≤ j s + 1 → v (e :: s) i = v s i}
  have agree_mem (s : Node) (hs : s ∈ R.nodes) : agree s ∈ U := by
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hdt.eventually (eventually_ge_atTop (j s + 2)))
    have hf : {i : ℕ | d i ≤ j s + 1}.Finite := by
      apply (finite_lt_nat m).subset
      intro i hi
      exact lt_of_not_ge (fun h => (show d i ≤ j s + 1 from hi).not_gt (hm i h))
    change ∀ᶠ e in (U : Filter Entry), ∀ i ∈ {i : ℕ | d i ≤ j s + 1}, v (e :: s) i = v s i
    exact (eventually_all_finite hf).mpr fun i _ => stable s hs i
  let C := fun s => E s ∩ agree s
  obtain ⟨Q, hQ, hkeep, hsub⟩ := fuse R T ht C
    (fun s hs => U.inter_mem (hE s) (agree_mem s hs))
  refine ⟨Q, hQ, hsub, ?_⟩
  intro i
  let S (k : ℕ) : Set (F i) :=
    if k + 1 < d i then (fun e => v (e :: node k) i) '' E (node k) else ∅
  have size (k : ℕ) : (S k).ncard ≤ d i := by
    unfold S
    split
    · exact hsize (node k) i
    · simp
  have tail (k : ℕ) (hk : d i ≤ k + 1) : S k ⊆ {v Q.stem i} := by
    simp [S, not_lt.mpr hk]
  have keys : ∀ s ∈ Q.nodes, v s i ∈ insert (v Q.stem i) (⋃ k, S k) := by
    refine step Q (mem_insert _ _) ?_
    intro s hs e he ih
    have edge := hkeep s hs e he
    by_cases hk : j s + 1 < d i
    · refine Or.inr (mem_iUnion.mpr ⟨j s, ?_⟩)
      simp only [S, ite_eq_left hk, hj s]
      exact ⟨e, edge.1, rfl⟩
    · rw [edge.2 i (le_of_not_gt hk)]
      exact ih
  have hsub' : (fun s => v s i) '' Q.nodes ⊆ insert (v Q.stem i) (⋃ k, S k) := by
    rintro _ ⟨s, hs, rfl⟩
    exact keys s hs
  exact (ncard_le_ncard hsub').trans
    ((Second.ncard_insert_iUnion_le_sq _ S (hd i) size tail).trans (Nat.sqrt_le _))


/-- The combinatorial Laver property of Lemma 9.1. A sequence of
hereditary, consistent, densely defined finite labels admits one pure
extension and one slalom. For each coordinate the labels selected by the
slalom are dense below that same extension. -/
theorem laver_slalom (hU : HasProperties.{u} U) (R : Laver U)
    (D : ∀ i, Laver U → F i → Prop)
    (down : ∀ i {S T : Laver U} {a}, S ≤ T → D i T a → D i S a)
    (unique : ∀ i {S a b}, D i S a → D i S b → a = b)
    (dense : ∀ i, DenseBelow R (fun T => ∃ a, D i T a))
    (w : B) (hw : ∀ i, 0 < w i) (hwt : Tendsto w atTop atTop) :
    ∃ Q, Pure Q R ∧ ∃ H : ∀ i, Set (F i),
      (∀ i, (H i).ncard ≤ w i) ∧
      ∀ i, DenseBelow Q (fun S => ∃ a ∈ H i, D i S a) := by
  classical
  have pick (s : Node) (i : ℕ) :
      ∃ T : Laver U, ∃ a : F i, s ∈ R.nodes →
        T ≤ R ∧ T.stem = s ∧ DenseBelow T (fun V => D i V a) := by
    by_cases hs : s ∈ R.nodes
    · obtain ⟨T, ht, a, hd⟩ := pure_decision (R.below s hs) (D i) (down i)
        ((dense i).mono (below_le hs))
      exact ⟨T, a, fun _ => ⟨ht.1.trans (below_le hs), ht.2, hd⟩⟩
    · obtain ⟨T, _, a, _⟩ := dense i R le_rfl
      exact ⟨T, a, fun h => (hs h).elim⟩
  choose T v hv using pick
  have ht (s : Node) (hs : s ∈ R.nodes) (i : ℕ) := (hv s i hs).2.1
  have stable (s : Node) (hs : s ∈ R.nodes) (i : ℕ) :
      {e : Entry | v (e :: s) i = v s i} ∈ U := by
    have hs' : s ∈ (T s i).nodes := by
      have hroot := (T s i).root
      rw [ht s hs i] at hroot
      exact hroot
    apply U.mem_of_superset ((T s i).split s hs')
    intro e he
    have hR := le_iff.mp (hv s i hs).1 he
    exact same_color (D i) (down i) (unique i)
      (P := T (e :: s) i) (Q := (T s i).below (e :: s) he)
      (ht _ hR i) (hv _ i hR).2.2 ((hv s i hs).2.2.mono (below_le he))
  obtain ⟨Q, hQ, hsub, hsize⟩ := thin_labels hU R T ht v stable w hw hwt
  refine ⟨Q, hQ, fun i => (fun s => v s i) '' Q.nodes, hsize, ?_⟩
  intro i S hs
  obtain ⟨s, hmem, hl⟩ := S.long_node (i + 1)
  have hsq := le_iff.mp hs hmem
  have hsr := le_iff.mp hQ.1 hsq
  have hle : S.below s hmem ≤ T s i :=
    (le_below ((below_le hmem).trans hs) hsq (List.suffix_refl _)).trans (hsub s hsq i hl)
  obtain ⟨V, hvS, hcolor⟩ := (hv s i hsr).2.2 _ hle
  exact ⟨V, hvS.trans (below_le hmem), v s i, mem_image_of_mem _ hsq, hcolor⟩

end Michael.Ultra.Laver
