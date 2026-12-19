module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Choose

/-!
# Eventual domination and intervals in Baire space

The notation follows §§1–3 and §§8–10 of *A model without Michael spaces*.
The ideal of §2 is the restriction of `BddStar` to subsets of `Mon`.
The bounds themselves can be arbitrary elements of `B`.
-/

@[expose] public section

namespace Michael

abbrev B := ℕ → ℕ

def LeStar (x y : B) : Prop := ∃ N, ∀ n ≥ N, x n ≤ y n

def downStar (A : Set B) : Set B := {x | ∃ y ∈ A, LeStar x y}

def Mon : Set B := {x | Monotone x}

def BPlus : Set B := {x | ∀ n, n ≤ x n}

def MonPlus : Set B := Mon ∩ BPlus

def BddStar (A : Set B) : Prop := ∃ g : B, ∀ f ∈ A, LeStar f g

/-- The interval predicate is total. The applications in the article take
`a ∈ MonPlus` and `q ∈ BPlus`. -/
def G (x a q : B) : Prop := ∀ N, ∃ n ≥ N, ∀ k, n ≤ k → k ≤ q n → x k ≤ a k

def Gaps (Z : Set B) (a : B) : Prop := ∀ q ∈ BPlus, ∃ z ∈ Z, G z a q

variable {x y z a q : B} {A C : Set B}

theorem mem_Mon_iff : x ∈ Mon ↔ ∀ n, x n ≤ x (n + 1) :=
  ⟨fun hx n => hx (Nat.le_succ n), monotone_nat_of_le_succ⟩

theorem LeStar.refl (x : B) : LeStar x x :=
  ⟨0, fun _ _ => le_rfl⟩

theorem LeStar.of_le (h : x ≤ y) : LeStar x y :=
  ⟨0, fun n _ => h n⟩

theorem LeStar.trans (hxy : LeStar x y) (hyz : LeStar y z) : LeStar x z := by
  obtain ⟨N, hN⟩ := hxy
  obtain ⟨M, hM⟩ := hyz
  exact ⟨max N M, fun n hn =>
    (hN n (le_max_left _ _ |>.trans hn)).trans (hM n (le_max_right _ _ |>.trans hn))⟩

theorem not_leStar_iff : ¬ LeStar x y ↔ ∀ N, ∃ n ≥ N, y n < x n := by
  constructor
  · intro h N
    by_contra hN
    exact h ⟨N, fun n hn => le_of_not_gt (fun he => hN ⟨n, hn, he⟩)⟩
  · rintro h ⟨N, hN⟩
    obtain ⟨n, hn, he⟩ := h N
    exact he.not_ge (hN n hn)

theorem mem_downStar_singleton : x ∈ downStar {y} ↔ LeStar x y := by
  simp [downStar]

theorem subset_downStar (A : Set B) : A ⊆ downStar A :=
  fun x hx => ⟨x, hx, LeStar.refl x⟩

theorem downStar_mono (h : A ⊆ C) : downStar A ⊆ downStar C := by
  rintro x ⟨y, hy, hxy⟩
  exact ⟨y, h hy, hxy⟩

theorem downStar_singleton_mono (h : LeStar x y) : downStar {x} ⊆ downStar {y} :=
  fun _ hu => mem_downStar_singleton.mpr ((mem_downStar_singleton.mp hu).trans h)

theorem downStar_idem (A : Set B) : downStar (downStar A) = downStar A := by
  refine Set.Subset.antisymm ?_ (subset_downStar _)
  rintro x ⟨y, ⟨z, hz, hyz⟩, hxy⟩
  exact ⟨z, hz, hxy.trans hyz⟩

/-- Running maximum, denoted by a superscript up-arrow in §9. -/
def runningMax (x : B) : B := fun n => (Finset.range (n + 1)).sup x

theorem le_runningMax_of_le (x : B) {i n : ℕ} (hi : i ≤ n) : x i ≤ runningMax x n :=
  Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem le_runningMax (x : B) : x ≤ runningMax x :=
  fun _ => le_runningMax_of_le x le_rfl

theorem runningMax_mem_Mon (x : B) : runningMax x ∈ Mon :=
  fun _ _ h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

theorem runningMax_le {n m : ℕ} (h : ∀ k ≤ n, x k ≤ m) : runningMax x n ≤ m :=
  Finset.sup_le fun k hk => h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- Diagonal maximum from §§2, 5, 8 and 9, with the identity included. -/
def diagonal (f : ℕ → B) : B :=
  fun n => max n ((Finset.range (n + 1)).sup fun i => f i n)

theorem diagonal_mem_BPlus (f : ℕ → B) : diagonal f ∈ BPlus :=
  fun _ => le_max_left _ _

theorem le_diagonal (f : ℕ → B) {i n : ℕ} (hi : i ≤ n) : f i n ≤ diagonal f n :=
  le_trans (Finset.le_sup (f := fun j => f j n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    (le_max_right _ _)

theorem leStar_diagonal (f : ℕ → B) (i : ℕ) : LeStar (f i) (diagonal f) :=
  ⟨i, fun _ hn => le_diagonal f hn⟩

theorem diagonal_mem_MonPlus {f : ℕ → B} (hf : ∀ i, f i ∈ Mon) :
    diagonal f ∈ MonPlus := by
  refine ⟨?_, diagonal_mem_BPlus _⟩
  intro m n h
  exact max_le (h.trans (diagonal_mem_BPlus f n))
    (Finset.sup_le fun i hi => (hf i h).trans
      (le_diagonal f ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans h)))

theorem BddStar.mono (h : BddStar C) (hAC : A ⊆ C) : BddStar A := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun f hf => hg f (hAC hf)⟩

theorem BddStar.of_countable (h : A.Countable) : BddStar A := by
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp h
  refine ⟨diagonal f, ?_⟩
  intro x hx
  obtain ⟨i, rfl⟩ := hf hx
  exact leStar_diagonal f i

theorem BddStar.exists_MonPlus (h : BddStar A) :
    ∃ g ∈ MonPlus, ∀ f ∈ A, LeStar f g := by
  obtain ⟨g, hg⟩ := h
  let F : ℕ → B := fun _ => runningMax g
  refine ⟨diagonal F, diagonal_mem_MonPlus (fun _ => runningMax_mem_Mon g), ?_⟩
  exact fun f hf => (hg f hf).trans
    ((LeStar.of_le (le_runningMax g)).trans (leStar_diagonal F 0))

theorem BddStar.iUnion {ι : Type*} [Countable ι] {S : ι → Set B}
    (h : ∀ i, BddStar (S i)) : BddStar (⋃ i, S i) := by
  unfold BddStar at h
  choose g hg using h
  obtain ⟨f, hf⟩ := BddStar.of_countable (Set.countable_range g)
  refine ⟨f, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact (hg i x hi).trans (hf (g i) (Set.mem_range_self i))

theorem bddStar_iUnion_iff {ι : Type*} [Countable ι] {S : ι → Set B} :
    BddStar (⋃ i, S i) ↔ ∀ i, BddStar (S i) :=
  ⟨fun h i => h.mono (Set.subset_iUnion S i), BddStar.iUnion⟩

theorem not_bddStar_iff : ¬ BddStar A ↔ ∀ g : B, ∃ f ∈ A, ¬ LeStar f g := by
  constructor
  · intro h g
    by_contra hg
    exact h ⟨g, fun f hf => by
      by_contra hn
      exact hg ⟨f, hf, hn⟩⟩
  · rintro h ⟨g, hg⟩
    obtain ⟨f, hf, hfg⟩ := h g
    exact hfg (hg f hf)

theorem not_bddStar_Mon : ¬ BddStar Mon := by
  apply not_bddStar_iff.mpr
  intro g
  refine ⟨fun n => runningMax g n + 1, ?_, not_leStar_iff.mpr ?_⟩
  · exact fun _ _ h => Nat.succ_le_succ (runningMax_mem_Mon g h)
  · exact fun n => ⟨n, le_rfl, Nat.lt_succ_of_le (le_runningMax g n)⟩

theorem LeStar.G (h : LeStar x a) (q : B) : Michael.G x a q := by
  obtain ⟨M, hM⟩ := h
  exact fun N => ⟨max N M, le_max_left _ _, fun k hk _ =>
    hM k ((le_max_right _ _).trans hk)⟩

theorem G.mono {x' a' q' : B} (h : G x a q) (hx : LeStar x' x)
    (ha : LeStar a a') (hq : LeStar q' q) : G x' a' q' := by
  obtain ⟨X, hX⟩ := hx
  obtain ⟨A, hA⟩ := ha
  obtain ⟨Q, hQ⟩ := hq
  intro N
  obtain ⟨n, hn, hwin⟩ := h (max (max N X) (max A Q))
  refine ⟨n, by omega, ?_⟩
  intro k hk he
  exact (hX k (by omega)).trans
    ((hwin k hk (he.trans (hQ n (by omega)))).trans (hA k (by omega)))

/-- Quantifying over all delays in one universe is equivalent to eventual
domination. In Theorem 1.5(2) the quantifier is restricted to old delays. -/
theorem forall_G_iff_leStar : (∀ q ∈ BPlus, G x a q) ↔ LeStar x a := by
  constructor
  · intro h
    by_contra he
    choose q hq hbad using not_leStar_iff.mp he
    obtain ⟨n, _, hn⟩ := h q hq 0
    exact (hbad n).not_ge (hn (q n) (hq n) le_rfl)
  · exact fun h q _ => h.G q

/-- A single delay suffices to defeat every member of a countable family
whose members all fail eventual domination by the specified bound. -/
theorem gaps_countable_iff (hc : A.Countable) :
    Gaps A a ↔ ∃ x ∈ A, LeStar x a := by
  constructor
  · intro h
    by_contra hn
    have hex (u : A) : ∃ q ∈ BPlus, ¬ G u.val a q := by
      by_contra he
      apply hn
      refine ⟨u.val, u.property, forall_G_iff_leStar.mp ?_⟩
      intro q hq
      by_contra hbad
      exact he ⟨q, hq, hbad⟩
    choose d _ hd using hex
    have : Countable A := hc.to_subtype
    obtain ⟨q, hq, hb⟩ := (BddStar.of_countable (Set.countable_range d)).exists_MonPlus
    obtain ⟨x, hx, hxq⟩ := h q hq.2
    let u : A := ⟨x, hx⟩
    exact hd u (hxq.mono (LeStar.refl _) (LeStar.refl _) (hb (d u) (Set.mem_range_self u)))
  · rintro ⟨x, hx, h⟩ q _
    exact ⟨x, hx, h.G q⟩

end Michael
