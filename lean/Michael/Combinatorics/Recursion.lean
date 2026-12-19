module

public import Michael.Combinatorics.Filter
public import Michael.Ordinals
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Recursion of invariant families through ω₁ (§8)

The specialization to all selectors gives clauses (1) and (2) of
Theorem 8.1 under CH. The Laver ultrafilter clause (3) requires an
additional preservation argument for the thinning task.
-/

@[expose] public section

open Cardinal

namespace Michael.Ultra

theorem invariant_empty : Invariant ∅ :=
  initial.invariant ⟨fun _ _ h => h, fun _ => le_rfl⟩

theorem invariant_chain {ι : Type*} [LinearOrder ι] (S : ι → Set Rule)
    (hs : Monotone S) (hi : ∀ i, Invariant (S i)) : Invariant (⋃ i, S i) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [Set.iUnion_of_empty]
    exact invariant_empty
  | inr h =>
    apply Invariant.iUnion hi
    intro i j
    exact ⟨max i j, hs (le_max_left _ _), hs (le_max_right _ _)⟩

/-- Perform one countable extension at each ordinal below ω₁ and take
the union of all resulting families. Each task holds at the stage
assigned to it. -/
theorem realize (P : OmegaOne → Set Rule → Prop)
    (step : ∀ i (A : Set Rule), A.Countable → Invariant A →
      ∃ C : Set Rule, A ⊆ C ∧ C.Countable ∧ Invariant C ∧ P i C) :
    ∃ A : Set Rule, Invariant A ∧ ∀ i, ∃ C ⊆ A, P i C := by
  classical
  have total (i : OmegaOne) (A : Set Rule) :
      ∃ C : Set Rule, A ⊆ C ∧ (A.Countable → Invariant A → C.Countable ∧ Invariant C ∧ P i C) := by
    by_cases ha : A.Countable ∧ Invariant A
    · obtain ⟨C, hs, hc⟩ := step i A ha.1 ha.2
      exact ⟨C, hs, fun _ _ => hc⟩
    · exact ⟨A, Set.Subset.rfl, fun h k => (ha ⟨h, k⟩).elim⟩
  choose next hsub hnext using total
  let F (i : OmegaOne) (rec : ∀ j : OmegaOne, j < i → Set Rule) :=
    next i (⋃ j : Set.Iio i, rec j.val j.property)
  let S : OmegaOne → Set Rule := wellFounded_lt.fix F
  have eq (i : OmegaOne) : S i = next i (⋃ j : Set.Iio i, S j.val) := by
    exact WellFounded.fix_eq wellFounded_lt F i
  have hs : Monotone S := by
    intro i j hij
    rcases hij.eq_or_lt with he | he
    · rw [he]
    · rw [eq j]
      exact Set.Subset.trans (Set.subset_iUnion (fun k : Set.Iio j => S k.val) ⟨i, he⟩)
        (hsub _ _)
  have stages (i : OmegaOne) : (S i).Countable ∧ Invariant (S i) ∧ P i (S i) := by
    induction i using WellFounded.induction (wellFounded_lt (α := OmegaOne)) with
    | h i ih =>
      have := (countable_Iio_omegaOne i).to_subtype
      rw [eq i]
      apply hnext
      · exact Set.countable_iUnion (fun j => (ih j.val (Set.mem_Iio.mp j.property)).1)
      · exact invariant_chain _ (fun _ _ h => hs h) (fun j => (ih j.val (Set.mem_Iio.mp j.property)).2.1)
  exact ⟨⋃ i, S i, invariant_chain S hs (fun i => (stages i).2.1),
    fun i => ⟨S i, Set.subset_iUnion S i, (stages i).2.2⟩⟩

theorem mk_selector_le : #Selector ≤ 𝔠 := by
  let X := Σ e : Entry, DigitWord e.m
  let code (S : Selector) : Set X := {x | x.2 ∈ S.pick x.1}
  have inj : Function.Injective code := by
    rintro ⟨u, hu, _⟩ ⟨v, hv, _⟩ he
    have eq : u = v := by
      funext e
      apply Finset.ext
      intro t
      exact Set.ext_iff.mp he ⟨e, t⟩
    subst v
    rfl
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
  have enc : Function.Injective (fun S => f '' code S) :=
    (Set.image_injective.mpr hf).comp inj
  exact (Cardinal.mk_le_of_injective enc).trans_eq Cardinal.mk_set_nat

theorem enumerate_selectors (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ s : OmegaOne → Selector, Function.Surjective s := by
  have le : #Selector ≤ #OmegaOne := mk_selector_le.trans_eq (ch.trans mk_omegaOne.symm)
  let empty : Selector := ⟨fun _ => ∅, fun _ => Finset.empty_subset _,
    ⟨1, fun _ => by simp⟩⟩
  exact Function.exists_surjective_iff.mpr ⟨⟨fun _ => empty⟩, (Cardinal.le_def _ _).mp le⟩

/-- The first two clauses of Theorem 8.1, with no assumptions on the
invariant family. The proof builds the family from CH. -/
theorem ultrafilter_of_CH (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter Entry,
      (∀ e, U ≠ pure e) ∧
      (∀ N, {e : Entry | N < e.m} ∈ U) ∧
      (∀ g ∈ Mon, {e | Dominates g e} ∈ U) ∧
      ∀ S : Selector, ∃ f ∈ MonPlus, ∀ q ∈ BPlus, ∀ N,
        {e | ∀ t ∈ S.pick e, W t f q N} ∈ U := by
  obtain ⟨s, hs⟩ := enumerate_selectors ch
  let P (i : OmegaOne) (A : Set Rule) := ∃ f ∈ MonPlus, selected (s i) f ∈ A
  have step (i : OmegaOne) (A : Set Rule) (hc : A.Countable) (ha : Invariant A) :
      ∃ C : Set Rule, A ⊆ C ∧ C.Countable ∧ Invariant C ∧ P i C := by
    obtain ⟨f, hf, hi⟩ := ha.addSelector hc (s i)
    exact ⟨insert (selected (s i) f) A, Set.subset_insert _ _, hc.insert _, hi,
      f, hf, Set.mem_insert _ _⟩
  obtain ⟨A, ha, hp⟩ := realize P step
  obtain ⟨U, hn, hl, hd, _, hu⟩ := ha.ultrafilter
  refine ⟨U, hn, hl, hd, ?_⟩
  intro S
  obtain ⟨i, rfl⟩ := hs S
  obtain ⟨C, hC, f, hf, hmem⟩ := hp i
  exact ⟨f, hf, hu _ _ (hC hmem)⟩

end Michael.Ultra
