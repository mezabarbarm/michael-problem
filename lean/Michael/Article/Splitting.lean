module

public import Michael.Combinatorics
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # A closed splitting test for unbounded sections (Lemma 2.1)

Tree nodes are finite lists, with the most recent entry first.
The entire subtree of the j-th son witnesses a strict inequality.
This formulation makes the test closed, including in the parameter.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set List Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace Michael.Article.Splitting

abbrev Addr := List ℕ
abbrev Locations := Addr → B
abbrev Heights := Addr → ℕ

def Split (f : B → B) (x : Locations) (k : Heights) : Prop :=
  ∀ s : Addr, s.length ≤ k s ∧ ∀ j : ℕ,
    (∀ i < s.length, x (j :: s) i = x s i) ∧
    ∀ t : Addr, j :: s <:+ t → j < f (x t) (k s)

theorem large_cell {I : Type*} [Countable I] {f : B → B} {S : Set B}
    (big : ¬ BddStar (f '' S)) (c : B → I) :
    ∃ a, ¬ BddStar (f '' {x ∈ S | c x = a}) := by
  by_contra hn
  push Not at hn
  apply big
  apply (BddStar.iUnion hn).mono
  rintro _ ⟨x,hx,rfl⟩
  exact mem_iUnion.mpr ⟨c x,x,⟨hx,rfl⟩,rfl⟩

theorem split_level {f : B → B} {S : Set B} (big : ¬ BddStar (f '' S)) (m : ℕ) :
    ∃ k ≥ m, ∀ j, ¬ BddStar (f '' {x ∈ S | j < f x k}) := by
  by_contra hn
  push Not at hn
  have chooseBound (k : ℕ) : ∃ j, m ≤ k → BddStar (f '' {x ∈ S | j < f x k}) := by
    by_cases h : m ≤ k
    · obtain ⟨j,hj⟩ := hn k h
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun a => (h a).elim⟩
  choose g hg using chooseBound
  let bad (i : ℕ) := f '' {x ∈ S | g (m+i) < f x (m+i)}
  obtain ⟨b,hb⟩ := BddStar.iUnion (S := bad) (fun i => hg _ (Nat.le_add_right m i))
  apply big
  refine ⟨fun n => max (g n) (b n),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : ∃ k ≥ m, g k < f x k
  · obtain ⟨k,hk,hh⟩ := h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (hb _ (mem_iUnion.mpr ⟨i,x,⟨hx,hh⟩,rfl⟩)).trans
      (LeStar.of_le (fun _ => le_max_right _ _))
  · exact ⟨m,fun k hk => (le_of_not_gt (fun hh => h ⟨k,hk,hh⟩)).trans (le_max_left _ _)⟩

variable {Y : ℕ → Type*} [∀ i, Finite (Y i)]

def Colors (c : B → ∀ i, Y i) (x : Locations) : Prop :=
  ∀ (s : Addr) (j : ℕ) (t : Addr), j :: s <:+ t →
    ∀ i < j, c (x t) i = c (x (j :: s)) i

theorem split_exists {f : B → B} {S : Set B}
    (big : ¬ BddStar (f '' S)) (c : B → ∀ i, Y i) :
    ∃ x k, Split f x k ∧ (∀ s, x s ∈ S) ∧ Colors c x := by
  let Piece := {A : Set B // ¬ BddStar (f '' A)}
  have pick (A : Piece) : ∃ x, x ∈ A.val := by
    by_contra h
    exact A.property ⟨id,fun _ ⟨x,hx,_⟩ => (h ⟨x,hx⟩).elim⟩
  have levels (A : Piece) (n : ℕ) := split_level A.property n
  choose l hl high using levels
  have cell (A : Piece) (n : ℕ) :
      ∃ U : Piece, U.val ⊆ A.val ∧
        ∀ u ∈ U.val, ∀ v ∈ U.val, ∀ i < n, u i = v i := by
    obtain ⟨w,hw⟩ := large_cell A.property (fun x (i : Fin n) => x i.val)
    refine ⟨⟨_,hw⟩,fun _ hx => hx.1,?_⟩
    intro u hu v hv i hi
    exact congrFun (hu.2.trans hv.2.symm) ⟨i,hi⟩
  have next (A : Piece) (n j : ℕ) :
      ∃ V : Piece, V.val ⊆ A.val ∧ (∀ x ∈ V.val, j < f x (l A n)) ∧
      (∀ u ∈ V.val, ∀ v ∈ V.val, ∀ i < n+1, u i = v i) ∧
      (∀ u ∈ V.val, ∀ v ∈ V.val, ∀ i < j, c u i = c v i) := by
    obtain ⟨U,hU,hu⟩ := cell ⟨_,high A n j⟩ (n+1)
    obtain ⟨w,hw⟩ := large_cell U.property (fun x (i : Fin j) => c x i.val)
    refine ⟨⟨_,hw⟩,fun _ hx => (hU hx.1).1,fun _ hx => (hU hx.1).2,
      fun u h v h' => hu u h.1 v h'.1,?_⟩
    intro u h v h' i hi
    exact congrFun (h.2.trans h'.2.symm) ⟨i,hi⟩
  choose child sub gt fixX fixY using next
  let stage : Addr → Piece := List.rec ⟨S,big⟩ (fun j s U => child U s.length j)
  have below (s t : Addr) (hst : s <:+ t) : (stage t).val ⊆ (stage s).val := by
    obtain ⟨r,rfl⟩ := hst
    induction r with
    | nil => exact Subset.rfl
    | cons j r ih => exact (sub _ _ j).trans ih
  choose x hx using fun s => pick (stage s)
  refine ⟨x,fun s => l (stage s) s.length,?_,fun s => below [] s nil_suffix (hx s),?_⟩
  · intro s
    refine ⟨hl _ _,fun j => ⟨?_,fun t ht => gt _ _ j _ (below _ _ ht (hx t))⟩⟩
    cases s with
    | nil => exact fun i hi => (Nat.not_lt_zero i hi).elim
    | cons e s =>
      exact fixX (stage s) s.length e _ (sub (stage (e :: s)) (s.length+1) j (hx (j :: e :: s))) _ (hx (e :: s))
  · exact fun s j t ht => fixY (stage s) s.length j _ (below _ _ ht (hx t)) _ (hx (j :: s))

def Rich (T : Set Addr) : Prop :=
  [] ∈ T ∧ ∀ s ∈ T, ∀ n, ∃ j ≥ n, j :: s ∈ T

theorem branch {T : Set Addr} (ht : Rich T) {f : B → B} (hf : Continuous f)
    {x : Locations} {k : Heights} (h : Split f x k) (g : B) :
    ∃ z ∈ closure (x '' T), (¬ LeStar (f z) g) ∧
      ∀ m : ℕ, z ∈ closure {u | ∃ s j, m < j ∧ j :: s ∈ T ∧ u = x (j :: s)} := by
  choose j hj hmem using fun s : T => ht.2 s.val s.property (max (g (k s.val)) s.val.length)
  let a : ℕ → T := Nat.rec ⟨[],ht.1⟩ (fun _ s => ⟨j s :: s.val,hmem s⟩)
  have step (i : ℕ) : (a (i+1)).val = j (a i) :: (a i).val := rfl
  have depth (i : ℕ) : (a i).val.length = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [step,length_cons,ih]
  have inc (i n : ℕ) (hn : i ≤ n) : (a i).val <:+ (a n).val := by
    induction n,hn using Nat.le_induction with
    | base => exact suffix_rfl
    | succ n _ ih => rw [step]; exact ih.trans (suffix_cons _ _)
  let z : B := fun i => x (a (i+1)).val i
  have tend : Tendsto (fun n => x (a n).val) atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [step,((h _).2 _).1 i (by rw [depth]; exact hn),ih]
  refine ⟨z,mem_closure_of_tendsto tend (Eventually.of_forall
    fun n => ⟨(a n).val,(a n).property,rfl⟩),not_leStar_iff.mpr ?_,?_⟩
  case refine_2 =>
    intro m
    apply mem_closure_of_tendsto tend
    filter_upwards [eventually_ge_atTop (m+2)] with n hn
    obtain _ | n := n
    · omega
    refine ⟨(a n).val,j (a n),?_,(a (n+1)).property,rfl⟩
    exact lt_of_lt_of_le (show m < (a n).val.length by rw [depth]; omega)
      ((le_max_right _ _).trans (hj _))
  intro N
  let s := (a N).val
  refine ⟨k s,(depth N).symm.le.trans (h s).1,?_⟩
  have u := (continuous_apply (k s)).comp hf
  have ht' := (u.tendsto z).comp tend
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop (N+1)).and
    (ht'.eventually ((isOpen_discrete {f z (k s)}).eventually_mem (mem_singleton _)))).exists
  change f (x (a m).val) (k s) = f z (k s) at he
  rw [← he]
  exact lt_of_le_of_lt ((le_max_left _ _).trans (hj (a N))) (((h s).2 _).2 _ (inc (N+1) m hm))

end Michael.Article.Splitting
end
