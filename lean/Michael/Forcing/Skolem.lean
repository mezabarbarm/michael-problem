module

public import Michael.Forcing.Proper

/-!
# Club of countable parameter sets closed under the Skolem operations

We work on the two sorts of the forcing and its subsets. Unboundedness
means extension of arbitrary countable parameters. Closure is under
unions of increasing countable sequences.
-/

@[expose] public section

open Set

namespace Michael.Forcing

universe u
variable {P : Type u}

structure PairClub (C : Set P → Set (Set P) → Prop) : Prop where
  unbounded : ∀ M E, M.Countable → E.Countable →
    ∃ M' E', M ⊆ M' ∧ E ⊆ E' ∧ M'.Countable ∧ E'.Countable ∧ C M' E'
  closed : ∀ (M : ℕ → Set P) (E : ℕ → Set (Set P)), Monotone M → Monotone E →
    (∀ n, (M n).Countable ∧ (E n).Countable ∧ C (M n) (E n)) →
    (⋃ n, M n).Countable ∧ (⋃ n, E n).Countable ∧ C (⋃ n, M n) (⋃ n, E n)

theorem finite_parameters {X : Type*} {M : ℕ → Set X} (hM : Monotone M)
    (l : List X) (hl : ∀ x ∈ l, x ∈ ⋃ n, M n) : ∃ n, ∀ x ∈ l, x ∈ M n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hl x List.mem_cons_self)
    obtain ⟨m,hm⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    refine ⟨max n m, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | ht
    · exact hM (le_max_left _ _) hn
    · exact hM (le_max_right _ _) (hm _ ht)

theorem SkolemClosed.iUnion {F : SkolemOps P} {M : ℕ → Set P}
    {E : ℕ → Set (Set P)} (hm : Monotone M) (he : Monotone E)
    (h : ∀ n, SkolemClosed F (M n) (E n)) :
    SkolemClosed F (⋃ n, M n) (⋃ n, E n) := by
  intro n l d hl hd
  obtain ⟨i,hi⟩ := finite_parameters hm l hl
  obtain ⟨j,hj⟩ := finite_parameters he d hd
  exact mem_iUnion.mpr ⟨max i j, h _ n l d (fun x hx => hm (le_max_left _ _) (hi x hx))
    (fun x hx => he (le_max_right _ _) (hj x hx))⟩

def skolemStep (F : SkolemOps P) (M : Set P) (E : Set (Set P)) : Set P :=
  M ∪ range (fun u : ℕ × List M × List E =>
    F u.1 (u.2.1.map Subtype.val) (u.2.2.map Subtype.val))

theorem skolemStep_mem (F : SkolemOps P) {M : Set P} {E : Set (Set P)}
    (n : ℕ) (l : List P) (d : List (Set P))
    (hl : ∀ x ∈ l, x ∈ M) (hd : ∀ D ∈ d, D ∈ E) : F n l d ∈ skolemStep F M E := by
  right
  refine ⟨(n, l.attachWith _ hl, d.attachWith _ hd), ?_⟩
  change F n ((l.attachWith _ hl).map Subtype.val) ((d.attachWith _ hd).map Subtype.val) =
    F n l d
  simp

theorem skolemStep_countable (F : SkolemOps P) {M : Set P} {E : Set (Set P)}
    (hM : M.Countable) (hE : E.Countable) : (skolemStep F M E).Countable := by
  let _ := hM.to_subtype
  let _ := hE.to_subtype
  exact hM.union (countable_range _)

/-- At a fixed countable collection of subsets the closure is still countable. -/
theorem skolemHull (F : SkolemOps P) {M : Set P} {E : Set (Set P)}
    (hM : M.Countable) (hE : E.Countable) :
    ∃ M' : Set P, M ⊆ M' ∧ M'.Countable ∧ SkolemClosed F M' E := by
  let K : ℕ → Set P := Nat.rec M (fun _ A => skolemStep F A E)
  have hinc : Monotone K := monotone_nat_of_le_succ fun _ => subset_union_left
  have hc (n : ℕ) : (K n).Countable := by
    induction n with
    | zero => exact hM
    | succ n ih => exact skolemStep_countable F ih hE
  refine ⟨⋃ n, K n, subset_iUnion K 0, countable_iUnion hc, ?_⟩
  intro n l d hl hd
  obtain ⟨i,hi⟩ := finite_parameters hinc l hl
  exact mem_iUnion.mpr ⟨i+1, skolemStep_mem F n l d hi hd⟩

theorem skolem_club (F : SkolemOps P) : PairClub (SkolemClosed F) where
  unbounded := by
    intro M E hm he
    obtain ⟨M', hsub, hc, hf⟩ := skolemHull F hm he
    exact ⟨M',E,hsub,Subset.refl _,hc,he,hf⟩
  closed M E hm he h :=
    ⟨countable_iUnion fun n => (h n).1, countable_iUnion fun n => (h n).2.1,
      SkolemClosed.iUnion hm he fun n => (h n).2.2⟩

theorem Proper.club [Preorder P] (hp : Proper P) :
    ∃ C : Set P → Set (Set P) → Prop, PairClub C ∧
      ∀ M E, M.Countable → E.Countable → C M E → ∀ p ∈ M, ∃ q ≤ p, Master M E q := by
  obtain ⟨F,hF⟩ := hp
  exact ⟨_, skolem_club F, hF⟩

end Michael.Forcing
