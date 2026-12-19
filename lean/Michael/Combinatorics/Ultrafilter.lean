module

public import Michael.Combinatorics.Slim

/-!
# Theorem 8.1, all three clauses for a single ultrafilter under CH
-/

@[expose] public section

open Set Filter Cardinal

namespace Michael.Ultra

/-- Coding a sequence of finite alphabets, a map and a width function.
The alphabets are identified with initial segments of the naturals. -/
structure Task where
  size : B
  digits : Entry → B
  bound : ∀ e i, digits e i < size i
  w : B
  pos : ∀ i, 0 < w i
  grows : Tendsto w atTop atTop

def Task.colors (t : Task) (e : Entry) (i : ℕ) : Fin (t.size i) :=
  ⟨t.digits e i, t.bound e i⟩

def Task.thin (t : Task) (D : Set Entry) : Prop :=
  ∀ i, ((fun e => t.colors e i) '' D).ncard ≤ t.w i

theorem mk_task_le : #Task ≤ 𝔠 := by
  let X := ℕ ⊕ ℕ ⊕ (Entry × ℕ)
  let code (t : Task) : X → ℕ :=
    Sum.elim t.size (Sum.elim t.w (fun p => t.digits p.1 p.2))
  have inj : Function.Injective code := by
    rintro ⟨m, g, _, w, _, _⟩ ⟨m', g', _, w', _, _⟩ he
    have h1 : m = m' := funext fun i => congrFun he (Sum.inl i)
    have h2 : w = w' := funext fun i => congrFun he (Sum.inr (Sum.inl i))
    have h3 : g = g' := funext fun e => funext fun i =>
      congrFun he (Sum.inr (Sum.inr (e, i)))
    subst m'
    subst w'
    subst g'
    rfl
  apply (Cardinal.mk_le_of_injective inj).trans
  rw [← power_def, mk_nat, ← aleph0_power_aleph0]
  exact power_le_power_left aleph0_ne_zero mk_le_aleph0

theorem enumerate_tasks (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ t : OmegaOne → Task, Function.Surjective t := by
  have le : #Task ≤ #OmegaOne := mk_task_le.trans_eq (ch.trans mk_omegaOne.symm)
  let first : Task := {
    size := fun _ => 1
    digits := fun _ _ => 0
    bound := fun _ _ => Nat.zero_lt_one
    w := fun i => i + 1
    pos := fun _ => Nat.zero_lt_succ _
    grows := tendsto_atTop.mpr fun n =>
      (eventually_ge_atTop n).mono fun i hi => hi.trans (Nat.le_succ i) }
  exact Function.exists_surjective_iff.mpr ⟨⟨fun _ => first⟩, (Cardinal.le_def _ _).mp le⟩

/-- Simultaneously meet all selector and thinning tasks. -/
theorem invariant_family_of_CH (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set Rule, Invariant A ∧
      (∀ S, ∃ f ∈ MonPlus, selected S f ∈ A) ∧
      ∀ t : Task, ∃ D, cell D ∈ A ∧ t.thin D := by
  obtain ⟨s, hs⟩ := enumerate_selectors ch
  obtain ⟨t, ht⟩ := enumerate_tasks ch
  let P (i : OmegaOne) (A : Set Rule) :=
    (∃ f ∈ MonPlus, selected (s i) f ∈ A) ∧ ∃ D, cell D ∈ A ∧ (t i).thin D
  have step (i : OmegaOne) (A : Set Rule) (hc : A.Countable) (ha : Invariant A) :
      ∃ C : Set Rule, A ⊆ C ∧ C.Countable ∧ Invariant C ∧ P i C := by
    obtain ⟨f, hf, hi⟩ := ha.addSelector hc (s i)
    obtain ⟨D, hD, hn⟩ := hi.slim (hc.insert _) (t i).colors _ (t i).pos (t i).grows
    exact ⟨insert (cell D) (insert (selected (s i) f) A),
      (subset_insert _ _).trans (subset_insert _ _), (hc.insert _).insert _, hD,
      ⟨f, hf, mem_insert_of_mem _ (mem_insert _ _)⟩, D, mem_insert _ _, hn⟩
  obtain ⟨A, ha, hp⟩ := realize P step
  refine ⟨A, ha, ?_, ?_⟩
  · intro S
    obtain ⟨i, rfl⟩ := hs S
    obtain ⟨C, hC, ⟨f, hf, hfC⟩, _⟩ := hp i
    exact ⟨f, hf, hC hfC⟩
  · intro r
    obtain ⟨i, rfl⟩ := ht r
    obtain ⟨C, hC, _, D, hm, hn⟩ := hp i
    exact ⟨D, hC hm, hn⟩

universe u

/-- The three properties of Theorem 8.1, with arbitrary sequences of
finite alphabets in any fixed universe. -/
structure HasProperties (U : Ultrafilter Entry) : Prop where
  nonprincipal : ∀ e, U ≠ pure e
  lengths : ∀ N, {e : Entry | N < e.m} ∈ U
  domination : ∀ g ∈ Mon, {e | Dominates g e} ∈ U
  selectors : ∀ S : Selector, ∃ f ∈ MonPlus, ∀ q ∈ BPlus, ∀ N,
    {e | ∀ t ∈ S.pick e, W t f q N} ∈ U
  laver : ∀ (F : ℕ → Type u) [_inst : ∀ i, Finite (F i)] (c : Entry → ∀ i, F i)
    (w : B), (∀ i, 0 < w i) → Tendsto w atTop atTop →
      ∃ D ∈ U, ∀ i, ((fun e => c e i) '' D).ncard ≤ w i

/-- The full statement of Theorem 8.1. -/
theorem theorem_8_1 (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter Entry, HasProperties.{u} U := by
  classical
  obtain ⟨A, ha, hs, ht⟩ := invariant_family_of_CH ch
  obtain ⟨U, hn, hl, hd, hc, hu⟩ := ha.ultrafilter
  refine ⟨U, hn, hl, hd, ?_, ?_⟩
  · intro S
    obtain ⟨f, hf, hmem⟩ := hs S
    exact ⟨f, hf, hu _ _ hmem⟩
  · intro F inst c w hw hwt
    have aux (i : ℕ) : ∃ m, Nonempty (F i ≃ Fin m) := Finite.exists_equiv_fin (F i)
    choose m he using aux
    let eq (i : ℕ) := Classical.choice (he i)
    let t : Task := ⟨m, fun e i => (eq i (c e i)).val, fun e i => (eq i (c e i)).isLt,
      w, hw, hwt⟩
    obtain ⟨D, hD, hthin⟩ := ht t
    refine ⟨D, hc D hD, ?_⟩
    intro i
    rw [← ncard_image_of_injective _ (eq i).injective, image_image]
    exact hthin i

end Michael.Ultra
