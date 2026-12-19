module

public import Michael.Combinatorics.Prefixes
public import Michael.Second.Covers

/-!
# Preserving the invariant while thinning a coordinate map, Lemma 8.4
-/

@[expose] public section

open Set Filter

namespace Michael.Ultra

variable {A : Set Rule} {F : ℕ → Type*} [∀ i, Finite (F i)]

/-- Successively choose a cell for each coordinate. All the cells are
retained in one countable enlargement of the original family. -/
theorem Invariant.addCells (ha : Invariant A) (hc : A.Countable) (c : Entry → ∀ i, F i) :
    ∃ C : Set Rule, A ⊆ C ∧ C.Countable ∧ Invariant C ∧
      ∃ v : ∀ i, F i, ∀ i, cell {e | c e i = v i} ∈ C := by
  let T := {S : Set Rule // S.Countable ∧ Invariant S}
  have step (i : ℕ) (S : T) : ∃ S' : T, S.val ⊆ S'.val ∧
      ∃ x : F i, cell {e | c e i = x} ∈ S'.val := by
    obtain ⟨n, ⟨eq⟩⟩ := Finite.exists_equiv_fin (F i)
    let D := fun j : Fin n => {e | c e i = eq.symm j}
    obtain ⟨j, hj⟩ := S.property.2.addPartition S.property.1 D
      (fun e => ⟨eq (c e i), (eq.symm_apply_apply _).symm⟩)
    exact ⟨⟨insert (cell (D j)) S.val, S.property.1.insert _, hj⟩,
      subset_insert _ _, eq.symm j, mem_insert _ _⟩
  choose next hsub hcell using step
  let U : ℕ → T := Nat.rec ⟨A, hc, ha⟩ next
  let S (n : ℕ) := (U n).val
  have hs : Monotone S := monotone_nat_of_le_succ fun n => hsub n (U n)
  have picked (i : ℕ) : ∃ x : F i, cell {e | c e i = x} ∈ S (i + 1) := hcell i (U i)
  choose v hv using picked
  exact ⟨⋃ n, S n, subset_iUnion S 0, countable_iUnion (fun n => (U n).property.1),
    invariant_chain S hs (fun n => (U n).property.2), v,
    fun i => mem_iUnion.mpr ⟨i + 1, hv i⟩⟩

omit [∀ i, Finite (F i)] in
/-- Realize a demand with a finite initial segment of the chosen cells. -/
theorem Uniform.solve_prefix {b : B} (hu : Uniform A b) (c : Entry → ∀ i, F i)
    (v : ∀ i, F i) (hv : ∀ i, cell {e | c e i = v i} ∈ A)
    (d : Demand) (hd : d.Valid A) (p : ℕ) :
    ∃ e : Entry, (∀ i < p, c e i = v i) ∧ d.Solved b e := by
  classical
  let R (i : ℕ) := cell {e | c e i = v i}
  let d' := {d with rules := d.rules ∪ (Finset.range p).image R}
  have hd' : d'.Valid A := by
    intro r hr
    rcases Finset.mem_union.mp hr with he | he
    · exact hd r he
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hv i
  obtain ⟨e, hN, hl, hR, ht⟩ := hu d' hd'
  exact ⟨e, fun i hi => hR (R i) (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))), hN, hl,
    fun r hr => hR r (Finset.mem_union_left _ hr), ht⟩

theorem uniform_add_cell_of_solutions {b : B} {D : Set Entry}
    (sol : ∀ d : Demand, d.Valid A → ∃ e ∈ D, d.Solved b e) :
    Uniform (insert (cell D) A) b := by
  classical
  intro d hd
  let d' := {d with rules := d.rules.erase (cell D)}
  have hd' : d'.Valid A := by
    intro r hr
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hr
    exact (mem_insert_iff.mp (hd r hm)).resolve_left hne
  obtain ⟨e, he, hN, hl, hR, ht⟩ := sol d' hd'
  refine ⟨e, hN, hl, ?_, ht⟩
  intro r hr
  by_cases h : r = cell D
  · subst r
    exact he
  · exact hR r (Finset.mem_erase.mpr ⟨h, hr⟩)

variable [∀ i, TopologicalSpace (F i)] [∀ i, DiscreteTopology (F i)]

/-- A single finite prefix problem, thinned using Lemma 7.1. -/
theorem Uniform.thin_spec {b : B} (hu : Uniform A b) (c : Entry → ∀ i, F i)
    (v : ∀ i, F i) (hv : ∀ i, cell {e | c e i = v i} ∈ A) (s : Spec A)
    (d : B) (hd : ∀ i, 0 < d i) (ht : Tendsto d atTop atTop) (j : ℕ) :
    ∃ D : Set Entry, (∀ h, ∃ e ∈ D, h ∈ s.openSet b e) ∧
      (∀ i, ((fun e => c e i) '' D).ncard ≤ d i) ∧
      ∀ i, d i ≤ j + 1 → (fun e => c e i) '' D ⊆ {v i} := by
  obtain ⟨p, hp⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (j + 2)))
  let I := {e : Entry | ∀ i < p, c e i = v i}
  let O (e : I) := s.openSet b e.val
  have cov (h : B) : ∃ e, h ∈ O e := by
    obtain ⟨e, he, hs⟩ := hu.solve_prefix c v hv _ (s.valid h) p
    exact ⟨⟨e, he⟩, hs⟩
  obtain ⟨_, _, hthin⟩ := Second.covers O (fun e => s.isOpen b e.val)
    (fun e => s.lower b e.val) cov (fun e => c e.val)
  obtain ⟨S, hs, hc⟩ := hthin d hd ht
  refine ⟨Subtype.val '' S, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨e, he, hh⟩ := hs h
    exact ⟨e.val, mem_image_of_mem _ he, hh⟩
  · intro i
    rw [image_image]
    exact (ncard_le_ncard (subset_insert _ _)).trans (hc i)
  · intro i hi
    have hi' : i < p := lt_of_not_ge (fun h => by have := hp i h; omega)
    rintro _ ⟨e, ⟨e', _, rfl⟩, rfl⟩
    exact e'.property i hi'

/-- Lemma 8.4. The added cell meets the full invariant and all width
limits simultaneously. -/
theorem Invariant.slim (ha : Invariant A) (hc : A.Countable)
    (c : Entry → ∀ i, F i) (w : B) (hw : ∀ i, 0 < w i) (ht : Tendsto w atTop atTop) :
    ∃ D : Set Entry, Invariant (insert (cell D) A) ∧
      ∀ i, ((fun e => c e i) '' D).ncard ≤ w i := by
  classical
  obtain ⟨C, hAC, hC, hi, v, hv⟩ := ha.addCells hc c
  obtain ⟨b, hb, hu⟩ := hi.uniform hC
  have := spec_countable hC
  have : Nonempty (Spec C) :=
    ⟨⟨∅, by simp, 0, 0, ∅, fun _ hg => (Finset.notMem_empty _ hg).elim⟩⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat (Spec C)
  let d : B := fun i => Nat.sqrt (w i)
  have hd : ∀ i, 0 < d i := fun i => Nat.sqrt_pos.mpr (hw i)
  have hdt : Tendsto d atTop atTop := Second.tendsto_sqrt ht
  choose D hcov hcard hagree using fun j => hu.thin_spec c v hv (s j) d hd hdt j
  refine ⟨⋃ j, D j, ?_, ?_⟩
  · apply Uniform.invariant _ hb
    apply uniform_add_cell_of_solutions
    intro u huA
    have huC : u.Valid C := fun r hr => hAC (huA r hr)
    obtain ⟨j, hj⟩ := hs (u.spec huC)
    obtain ⟨e, he, hsol⟩ := hcov j u.param
    rw [hj] at hsol
    exact ⟨e, mem_iUnion.mpr ⟨j, he⟩, Demand.solve_of_mem huC hsol⟩
  · intro i
    rw [image_iUnion]
    have hbnd := Second.ncard_insert_iUnion_le_sq (v i)
      (fun j => (fun e => c e i) '' D j) (hd i) (fun j => hcard j i)
      (fun j hj => hagree j i hj)
    exact (ncard_le_ncard (subset_insert _ _)).trans (hbnd.trans (Nat.sqrt_le _))

end Michael.Ultra
