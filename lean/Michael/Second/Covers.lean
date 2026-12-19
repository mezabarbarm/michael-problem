module

public import Michael.Combinatorics
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.Set.Card

/-!
# Selection for open lower covers, Lemma 7.1

We prove the induction step directly for a prefix with successful
children. Subsequence convergence allows all but the first
`sqrt (w i) - 1` chosen children to use the limit digit at coordinate
`i`. A hypothetical failure at the root then yields an infinite path
of failures, contradicting openness. No labelled tree is assumed.
-/

@[expose] public section

open Set Filter Topology

namespace Michael.Second

theorem tendsto_sqrt {w : B} (hw : Tendsto w atTop atTop) :
    Tendsto (fun i => Nat.sqrt (w i)) atTop atTop :=
  tendsto_atTop.mpr fun k => (hw.eventually (eventually_ge_atTop (k*k))).mono
    fun _ h => Nat.le_sqrt.mpr h

private theorem ncard_union_prefix {α : Type*} [Finite α] (S : ℕ → Set α)
    {d : ℕ} (hs : ∀ k, (S k).ncard ≤ d) (n : ℕ) :
    (⋃ k < n, S k).ncard ≤ n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsub : (⋃ k < n + 1, S k) ⊆ (⋃ k < n, S k) ∪ S n := by
        intro x hx
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk' | rfl
        · exact Or.inl (mem_iUnion₂.mpr ⟨k, hk', hxk⟩)
        · exact Or.inr hxk
      rw [Nat.succ_mul]
      exact (ncard_le_ncard hsub).trans ((ncard_union_le _ _).trans (Nat.add_le_add ih (hs n)))

/-- The common estimate in Lemmas 7.1 and 8.4. -/
theorem ncard_insert_iUnion_le_sq {α : Type*} [Finite α] (v : α) (S : ℕ → Set α)
    {d : ℕ} (hd : 0 < d) (hs : ∀ k, (S k).ncard ≤ d)
    (he : ∀ k, d ≤ k + 1 → S k ⊆ {v}) :
    (insert v (⋃ k, S k)).ncard ≤ d * d := by
  have hsub : insert v (⋃ k, S k) ⊆ insert v (⋃ k < d - 1, S k) := by
    rintro x (rfl | hx)
    · exact mem_insert _ _
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    by_cases h : k < d - 1
    · exact Or.inr (mem_iUnion₂.mpr ⟨k, h, hk⟩)
    · exact Or.inl (he k (by omega) hk)
  refine (ncard_le_ncard hsub).trans ((ncard_insert_le _ _).trans ?_)
  calc
    _ ≤ (d - 1) * d + d := Nat.add_le_add (ncard_union_prefix S hs _) hd
    _ = d * d := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ d from hd)]

variable {D : Type*} {F : ℕ → Type*} [∀ i, Finite (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, DiscreteTopology (F i)]

/-- The lower closure of a cylinder based on the first `m` digits. -/
def lowerPrefix (a : B) (m : ℕ) : Set B := {x | ∀ i < m, x i ≤ a i}

private def Good (O : D → Set B) (c : D → ∀ i, F i) (a : B) (m : ℕ) : Prop :=
  ∃ v ∈ closure (range c), ∀ w : B, (∀ i, 0 < w i) → Tendsto w atTop atTop →
    ∃ S : Set D, (∀ h ∈ lowerPrefix a m, ∃ e ∈ S, h ∈ O e) ∧
      ∀ i, (insert (v i) ((fun e => c e i) '' S)).ncard ≤ w i

omit [∀ i, Finite (F i)] [∀ i, DiscreteTopology (F i)] in
private theorem good_leaf (O : D → Set B) (c : D → ∀ i, F i) (a : B) (m : ℕ)
    (e : D) (he : lowerPrefix a m ⊆ O e) : Good O c a m := by
  refine ⟨c e, subset_closure (mem_range_self _), ?_⟩
  intro w hw _
  exact ⟨{e}, fun _ hx => ⟨e, rfl, he hx⟩, fun i => by simpa using (show 1 ≤ w i from hw i)⟩

omit [∀ i, Finite (F i)] in
/-- Convergence in the discrete product gives agreement on all
coordinates whose width does not exceed the prescribed threshold. -/
private theorem large_child {v : ∀ i, F i} {u : ℕ → ∀ i, F i}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ht : Tendsto (u ∘ φ) atTop (𝓝 v))
    {d : B} (hd : Tendsto d atTop atTop) (k : ℕ) :
    ∃ n ≥ k, ∀ i, d i ≤ k + 1 → u n i = v i := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hd.eventually (eventually_ge_atTop (k + 2)))
  have ha : ∀ᶠ l in atTop, ∀ i ∈ {j : ℕ | j < m}, u (φ l) i = v i := by
    apply (eventually_all_finite (finite_lt_nat m)).mpr
    intro i _
    exact (tendsto_pi_nhds.mp ht i).eventually
      ((isOpen_discrete {v i}).eventually_mem (mem_singleton _))
  obtain ⟨l, hkl, hl⟩ := ((eventually_ge_atTop k).and ha).exists
  refine ⟨φ l, hkl.trans (hφ.id_le l), ?_⟩
  intro i hi
  exact hl i (show i < m from lt_of_not_ge (fun h => by have := hm i h; omega))

private theorem good_parent (O : D → Set B) (c : D → ∀ i, F i) (a : B) (m : ℕ)
    (ch : ∀ n, Good O c (Function.update a m n) (m + 1)) : Good O c a m := by
  unfold Good at ch
  choose u hu hsel using ch
  obtain ⟨v, hv, φ, hφ, ht⟩ := isClosed_closure.isCompact.tendsto_subseq hu
  refine ⟨v, hv, ?_⟩
  intro w hw hwt
  let d : B := fun i => Nat.sqrt (w i)
  have hd : ∀ i, 0 < d i := fun i => Nat.sqrt_pos.mpr (hw i)
  have hdt : Tendsto d atTop atTop := tendsto_sqrt hwt
  choose n hn hn' using large_child hφ ht hdt
  let r : ℕ → B := fun k i => if d i ≤ k + 1 then 1 else d i
  have hr : ∀ k i, 0 < r k i := by
    intro k i
    unfold r
    split
    · exact Nat.zero_lt_one
    · exact hd i
  have hrt : ∀ k, Tendsto (r k) atTop atTop := by
    intro k
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hdt.eventually (eventually_ge_atTop (max (k + 2) b))] with i hi
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hi
    simpa [r, not_le.mpr (show k+1 < d i from h₁)] using h₂
  choose S hS hs using fun k => hsel (n k) (r k) (hr k) (hrt k)
  refine ⟨⋃ k, S k, ?_, ?_⟩
  · intro x hx
    have hmem : x ∈ lowerPrefix (Function.update a m (n (x m))) (m + 1) := by
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · simpa [Function.update_of_ne h.ne] using hx i h
      · simpa using hn (x i)
    obtain ⟨e, he, hxe⟩ := hS (x m) x hmem
    exact ⟨e, mem_iUnion.mpr ⟨x m, he⟩, hxe⟩
  · intro i
    rw [image_iUnion]
    refine (ncard_insert_iUnion_le_sq _ _ (hd i) ?_ ?_).trans (Nat.sqrt_le _)
    · intro k
      refine (ncard_le_ncard (subset_insert _ _)).trans ((hs k i).trans ?_)
      unfold r
      split
      · exact hd i
      · exact le_rfl
    · intro k hk x hx
      have h1 := hs k i
      simp only [r, ite_eq_left hk] at h1
      exact ((ncard_le_one_iff_subsingleton.mp h1) (Or.inr hx) (mem_insert _ _)).trans
        (hn' k i hk)

/-- An obstruction at the empty prefix and a choice of an obstruction
at the next level would give one infinite sequence of obstructed prefixes. -/
private theorem bad_path (O : D → Set B) (c : D → ∀ i, F i)
    (h : ¬ Good O c (fun _ => 0) 0) :
    ∃ x : B, ∀ m, ∃ a : B, ¬ Good O c a m ∧ ∀ i < m, a i = x i := by
  let Bad (m : ℕ) := {a : B // ¬ Good O c a m}
  have step : ∀ m, ∀ a : Bad m, ∃ b : Bad (m+1), ∀ i < m, b.val i = a.val i := by
    intro m a
    have hex : ∃ n, ¬ Good O c (Function.update a.val m n) (m+1) := by
      by_contra he
      exact a.property (good_parent O c a.val m (fun n => by
        by_contra hn
        exact he ⟨n, hn⟩))
    obtain ⟨n, hn⟩ := hex
    exact ⟨⟨_, hn⟩, fun i hi => Function.update_of_ne hi.ne _ _⟩
  choose next hn using step
  let q : ∀ m, Bad m := Nat.rec (motive := Bad) ⟨_, h⟩ next
  refine ⟨fun i => (q (i+1)).val i, fun m => ⟨(q m).val, (q m).property, ?_⟩⟩
  intro i hi
  change i+1 ≤ m at hi
  induction m, hi using Nat.le_induction with
  | base => rfl
  | succ m hle ih => exact (hn m (q m) i hle).trans ih

/-- Lemma 7.1. The anchor is chosen before the width function. -/
theorem covers (O : D → Set B) (ho : ∀ e, IsOpen (O e)) (hl : ∀ e, IsLowerSet (O e))
    (hc : ∀ h, ∃ e, h ∈ O e) (c : D → ∀ i, F i) :
    ∃ v ∈ closure (range c), ∀ w : B, (∀ i, 0 < w i) → Tendsto w atTop atTop →
      ∃ S : Set D, (∀ h, ∃ e ∈ S, h ∈ O e) ∧
        ∀ i, (insert (v i) ((fun e => c e i) '' S)).ncard ≤ w i := by
  have hroot : Good O c (fun _ => 0) 0 := by
    by_contra hbad
    obtain ⟨x, hx⟩ := bad_path O c hbad
    obtain ⟨e, he⟩ := hc x
    have hU := (ho e).mem_nhds he
    simp only [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨I, t, ht, hsub⟩ := hU
    let m := I.sup id + 1
    obtain ⟨a, ha, heq⟩ := hx m
    apply ha
    apply good_leaf O c a m e
    intro y hy
    let z : B := fun i => if i < m then x i else y i
    have hz : z ∈ O e := by
      apply hsub
      intro i hi
      have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.mp hi))
      simpa [z, him] using mem_of_mem_nhds (ht i)
    apply hl e _ hz
    intro i
    unfold z
    split
    · rename_i h
      exact (hy i h).trans_eq (heq i h)
    · exact le_rfl
  obtain ⟨v, hv, hsel⟩ := hroot
  refine ⟨v, hv, ?_⟩
  intro w hw ht
  obtain ⟨S, hS, hb⟩ := hsel w hw ht
  exact ⟨S, fun h => hS h (fun _ hi => (Nat.not_lt_zero _ hi).elim), hb⟩

end Michael.Second
