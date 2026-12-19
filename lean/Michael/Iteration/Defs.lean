module

public import Michael.Forcing.Completion
public import Mathlib.Data.Set.Countable

/-!
# Countable-support iterations with total coordinate names

A presentation gives the small type of total names and a designated top
name at each coordinate. Its comparison table takes only earlier coordinates
as parameters. The laws are local preorder laws and persistence when the
prefix is strengthened. No global order, projection, preservation or
genericity theorem is part of the supplied data.

The corresponding Boolean interpretation and the production of iterands
by transfinite recursion are separate issues.
-/

@[expose] public section

open Set

namespace Michael.Iteration

universe u v

variable {ι : Type u} [LinearOrder ι]

abbrev Prefix (C : ι → Type v) (i : ι) := ∀ j : Iio i, C j.val

def prior {C : ι → Type v} (x : ∀ i, C i) (i : ι) : Prefix C i := fun j => x j.val

theorem prefix_congr {C : ι → Type v} {x y : ∀ i, C i} {i : ι}
    (h : ∀ j < i, x j = y j) : prior x i = prior y i :=
  funext fun j => h j.val j.property

/-- Local data only. The comparison at i is read against the earlier
coordinates of the stronger condition. All names are totalized. -/
structure System (ι : Type u) [LinearOrder ι] where
  C : ι → Type v
  trivial : ∀ i, C i
  cmp : ∀ i, Prefix C i → C i → C i → Prop
  refl : ∀ i h x, cmp i h x x
  top : ∀ i h x, cmp i h x (trivial i)
  trans : ∀ i h {x y z}, cmp i h x y → cmp i h y z → cmp i h x z
  mono : ∀ i (p q : ∀ j, C j),
    {j | p j ≠ trivial j}.Countable → {j | q j ≠ trivial j}.Countable →
    (∀ j < i, cmp j (prior p j) (p j) (q j)) →
    ∀ {x y}, cmp i (prior q i) x y → cmp i (prior p i) x y

/-- A set of countable-support functions. The coordinate types may vary. -/
structure Condition (S : System.{u,v} ι) where
  coord : ∀ i, S.C i
  small : {i | coord i ≠ S.trivial i}.Countable

namespace Condition

variable {S : System.{u,v} ι}

instance : CoeFun (Condition S) (fun _ => ∀ i, S.C i) := ⟨coord⟩

@[ext]
theorem ext {p q : Condition S} (he : ∀ i, p i = q i) : p = q := by
  cases p
  cases q
  congr 1
  exact funext he

def support (p : Condition S) : Set ι := {i | p i ≠ S.trivial i}

theorem countable_support (p : Condition S) : p.support.Countable := p.small

theorem outside {p : Condition S} {i : ι} (hi : i ∉ p.support) : p i = S.trivial i :=
  Classical.byContradiction fun h => hi h

instance : Preorder (Condition S) where
  le p q := ∀ i, S.cmp i (prior p.coord i) (p i) (q i)
  le_refl p i := S.refl i _ _
  le_trans p q r hpq hqr i :=
    S.trans i _ (hpq i) (S.mono i p.coord q.coord p.small q.small (fun j _ => hpq j) (hqr i))

theorem le_iff {p q : Condition S} :
    p ≤ q ↔ ∀ i, S.cmp i (prior p.coord i) (p i) (q i) := Iff.rfl

instance : OrderTop (Condition S) where
  top := ⟨S.trivial, by simp⟩
  le_top p i := S.top i _ _

@[simp] theorem top_apply (i : ι) : (⊤ : Condition S) i = S.trivial i := rfl

@[simp] theorem support_top : (⊤ : Condition S).support = ∅ := by
  ext i
  simp [support]

/-- Replace precisely the coordinates in J by those of q. -/
noncomputable def splice (p q : Condition S) (J : Set ι) : Condition S := by
  classical
  refine ⟨fun i => if i ∈ J then q i else p i, (p.small.union q.small).mono ?_⟩
  intro i h
  by_cases hi : i ∈ J
  · exact Or.inr (by simpa only [mem_ofPred_eq, ite_eq_left hi] using h)
  · exact Or.inl (by simpa only [mem_ofPred_eq, ite_eq_right hi] using h)

theorem splice_mem (p q : Condition S) {J : Set ι} {i : ι} (hi : i ∈ J) :
    p.splice q J i = q i := by
  classical
  exact ite_eq_left hi

theorem splice_out (p q : Condition S) {J : Set ι} {i : ι} (hi : i ∉ J) :
    p.splice q J i = p i := by
  classical
  exact ite_eq_right hi

theorem support_splice (p q : Condition S) (J : Set ι) :
    (p.splice q J).support = (p.support \ J) ∪ (q.support ∩ J) := by
  ext i
  by_cases hi : i ∈ J
  · simp [support, hi, splice_mem p q hi]
  · simp [support, hi, splice_out p q hi]

/-- Restriction as a condition on the full coordinate set. -/
noncomputable def cut (p : Condition S) (J : Set ι) := (⊤ : Condition S).splice p J

theorem cut_mem (p : Condition S) {J : Set ι} {i : ι} (hi : i ∈ J) :
    p.cut J i = p i := splice_mem _ _ hi

theorem cut_out (p : Condition S) {J : Set ι} {i : ι} (hi : i ∉ J) :
    p.cut J i = S.trivial i := splice_out _ _ hi

@[simp] theorem support_cut (p : Condition S) (J : Set ι) :
    (p.cut J).support = p.support ∩ J := by
  simp [cut, support_splice]

theorem cut_cut (p : Condition S) {I J : Set ι} (h : I ⊆ J) :
    (p.cut J).cut I = p.cut I := by
  ext i
  by_cases hi : i ∈ I
  · rw [cut_mem _ hi, cut_mem _ hi, cut_mem _ (h hi)]
  · rw [cut_out _ hi, cut_out _ hi]

theorem cut_eq_self {p : Condition S} {J : Set ι} (hp : p.support ⊆ J) : p.cut J = p := by
  ext i
  by_cases hi : i ∈ J
  · exact cut_mem p hi
  · rw [cut_out _ hi, outside (fun h => hi (hp h))]

theorem le_cut (p : Condition S) (J : Set ι) : p ≤ p.cut J := by
  intro i
  by_cases hi : i ∈ J
  · rw [cut_mem _ hi]
    exact S.refl _ _ _
  · rw [cut_out _ hi]
    exact S.top _ _ _

theorem prefix_cut (p : Condition S) {J : Set ι} (hj : IsLowerSet J) {i : ι} (hi : i ∈ J) :
    prior (p.cut J).coord i = prior p.coord i :=
  prefix_congr fun _ h => cut_mem _ (hj h.le hi)

theorem cut_mono {J : Set ι} (hj : IsLowerSet J) {p q : Condition S} (h : p ≤ q) :
    p.cut J ≤ q.cut J := by
  intro i
  by_cases hi : i ∈ J
  · rw [prefix_cut _ hj hi, cut_mem _ hi, cut_mem _ hi]
    exact h i
  · rw [cut_out q hi]
    exact S.top _ _ _

theorem splice_cut (p q : Condition S) (J : Set ι) :
    (p.splice q J).cut J = q.cut J := by
  ext i
  by_cases hi : i ∈ J
  · rw [cut_mem _ hi, cut_mem _ hi, splice_mem _ _ hi]
  · rw [cut_out _ hi, cut_out _ hi]

/-- Lifting a strengthening of the initial segment keeps all tail names. -/
theorem splice_le {J : Set ι} (hj : IsLowerSet J) {p q : Condition S}
    (h : q ≤ p.cut J) : p.splice q J ≤ p := by
  intro i
  by_cases hi : i ∈ J
  · have hp : prior (p.splice q J).coord i = prior q.coord i :=
      prefix_congr fun _ h' => splice_mem _ _ (hj h'.le hi)
    have hc := h i
    rw [cut_mem _ hi] at hc
    rw [hp, splice_mem _ _ hi]
    exact hc
  · rw [splice_out _ _ hi]
    exact S.refl _ _ _

end Condition

end Michael.Iteration
