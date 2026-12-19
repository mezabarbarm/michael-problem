module

public import Michael.Combinatorics.Add
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Extending an invariant family to a nonprincipal ultrafilter (§8)

The finite intersection argument needs the invariant on finite subfamilies.
It requires neither countability of the final family nor a uniform witness.
-/

@[expose] public section

namespace Michael.Ultra

instance : Countable Entry := by
  let code : Entry → (Σ m, Finset (DigitWord m)) := fun e => ⟨e.m, e.L⟩
  have inj : Function.Injective code := by
    rintro ⟨m, hm, L, _, _⟩ ⟨n, hn, K, _, _⟩ h
    change (⟨m, L⟩ : Σ j, Finset (DigitWord j)) = ⟨n, K⟩ at h
    cases h
    rfl
  exact inj.countable

def Dominates (g : B) (e : Entry) : Prop :=
  ∃ t ∈ e.L, ∀ k : Fin e.m, g k.val ≤ t k

def Demand.target (d : Demand) : Set Entry :=
  {e | d.N < e.m ∧ (∀ r ∈ d.rules, r.holds d.q d.N e) ∧
    ∀ g ∈ d.req, Dominates g e}

variable {A : Set Rule}

theorem Invariant.target_nonempty (h : Invariant A) {d : Demand} (hd : d.Valid A) :
    d.target.Nonempty := by
  obtain ⟨_, _, sol⟩ := h d.rules (fun r hr => hd r hr)
  obtain ⟨e, hN, _, hr, u, hu, _⟩ := sol d rfl
  exact ⟨e, hN, hr, fun g hg => ⟨u g, (hu g hg).1, (hu g hg).2.2⟩⟩

def Basic (A : Set Rule) (U : Set Entry) : Prop :=
  ∃ d : Demand, d.Valid A ∧ d.target ⊆ U

theorem basic_univ (A : Set Rule) : Basic A Set.univ := by
  let d : Demand :=
    ⟨∅, 0, 0, id, fun _ => le_rfl, ∅, fun _ hg => (Finset.notMem_empty _ hg).elim⟩
  exact ⟨d, fun _ hr => (Finset.notMem_empty _ hr).elim, Set.subset_univ _⟩

theorem Basic.inter {U V : Set Entry} (hu : Basic A U) (hv : Basic A V) :
    Basic A (U ∩ V) := by
  classical
  obtain ⟨u, hud, hut⟩ := hu
  obtain ⟨v, hvd, hvt⟩ := hv
  let d : Demand := {
    rules := u.rules ∪ v.rules
    N := max u.N v.N
    len := 0
    q := fun k => max (u.q k) (v.q k)
    hq := fun k => (u.hq k).trans (le_max_left _ _)
    req := u.req ∪ v.req
    mono := fun g hg => (Finset.mem_union.mp hg).elim (u.mono g) (v.mono g) }
  refine ⟨d, fun r hr => (Finset.mem_union.mp hr).elim (hud r) (hvd r), ?_⟩
  rintro e ⟨hN, hR, hg⟩
  refine ⟨hut ?_, hvt ?_⟩
  · exact ⟨lt_of_le_of_lt (le_max_left _ _) hN, fun r hr =>
      r.weaken (fun _ => le_max_left _ _) (le_max_left _ _)
        (hR r (Finset.mem_union_left _ hr)), fun g hh => hg g (Finset.mem_union_left _ hh)⟩
  · exact ⟨lt_of_le_of_lt (le_max_right _ _) hN, fun r hr =>
      r.weaken (fun _ => le_max_right _ _) (le_max_right _ _)
        (hR r (Finset.mem_union_right _ hr)), fun g hh => hg g (Finset.mem_union_right _ hh)⟩

theorem Invariant.finite_intersection (h : Invariant A) (T : Finset (Set Entry))
    (hT : (T : Set (Set Entry)) ⊆ {s | Basic A s}) :
    (⋂₀ (T : Set (Set Entry))).Nonempty := by
  classical
  have hb : Basic A (⋂₀ (T : Set (Set Entry))) := by
    induction T using Finset.induction_on with
    | empty => simpa using basic_univ A
    | @insert s T _ ih =>
      rw [Finset.coe_insert, Set.sInter_insert]
      exact (show Basic A s from hT (Finset.mem_insert_self _ _)).inter
        (ih (fun _ ht => hT (Finset.mem_insert_of_mem ht)))
  obtain ⟨d, hd, hs⟩ := hb
  exact (h.target_nonempty hd).mono hs

/-- Clauses (1) and (2) for all recorded rules, and inclusion of every
recorded cell. The recursion producing a sufficiently large family of
rules is a separate step. -/
theorem Invariant.ultrafilter (h : Invariant A) :
    ∃ U : Ultrafilter Entry,
      (∀ e, U ≠ pure e) ∧
      (∀ N, {e : Entry | N < e.m} ∈ U) ∧
      (∀ g ∈ Mon, {e | Dominates g e} ∈ U) ∧
      (∀ D, cell D ∈ A → D ∈ U) ∧
      ∀ S f, selected S f ∈ A → ∀ q ∈ BPlus, ∀ N,
        {e | ∀ t ∈ S.pick e, W t f q N} ∈ U := by
  classical
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    {s | Basic A s} h.finite_intersection
  have lengths (N : ℕ) : {e : Entry | N < e.m} ∈ U := by
    let d : Demand :=
      ⟨∅, N, 0, id, fun _ => le_rfl, ∅, fun _ hg => (Finset.notMem_empty _ hg).elim⟩
    exact hU ⟨d, fun _ hr => (Finset.notMem_empty _ hr).elim, fun _ ht => ht.1⟩
  have rules (r : Rule) (hr : r ∈ A) (q : B) (hq : q ∈ BPlus) (N : ℕ) :
      {e | r.holds q N e} ∈ U := by
    let d : Demand :=
      ⟨{r}, N, 0, q, hq, ∅, fun _ hg => (Finset.notMem_empty _ hg).elim⟩
    refine hU ⟨d, ?_, fun _ ht => ht.2.1 r (Finset.mem_singleton_self _)⟩
    intro t ht
    exact (Finset.mem_singleton.mp ht).symm ▸ hr
  refine ⟨U, ?_, lengths, ?_, fun D hD => rules _ hD id (fun _ => le_rfl) 0,
    fun S f hr q hq N => rules _ hr q hq N⟩
  · intro e he
    have hm := lengths e.m
    rw [he, Ultrafilter.mem_pure] at hm
    exact (lt_irrefl e.m) hm
  · intro g hg
    let d : Demand :=
      ⟨∅, 0, 0, id, fun _ => le_rfl, {g},
        fun _ h' => (Finset.mem_singleton.mp h').symm ▸ hg⟩
    exact hU ⟨d, fun _ hr => (Finset.notMem_empty _ hr).elim,
      fun _ ht => ht.2.2 g (Finset.mem_singleton_self _)⟩

end Michael.Ultra
