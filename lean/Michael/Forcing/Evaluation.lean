module

public import Michael.Forcing.External

/-!
# External evaluation and the atomic truth lemma

The ground data specifies the names under consideration, closed under
immediate children, and a family of subsets of the forcing. Two explicit
kinds of dense tests for each pair of names ensure atomic truth. If both
collections are externally countable, adjoining all the tests still gives
a countable family. No model-of-ZFC assumption follows from these facts.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet Order

namespace Michael.Forcing.External

open Completion

universe u

abbrev Name (P : Type u) [Preorder P] := BVSet.{u,u} (Completion P)

variable {P : Type u} [Preorder P]

/-- Evaluation retains those children whose coefficient is accepted. -/
def evaluate (G : PFilter P) : Name P → PSet.{u}
  | .mk ι A w => PSet.mk {i : ι // Accept G (w i)} fun i => evaluate G (A i.val)

variable {G : PFilter P}

theorem mem_evaluate (x : PSet.{u}) (y : Name P) :
    x ∈ evaluate G y ↔
      ∃ i : y.Index, Accept G (y.weight i) ∧ PSet.Equiv x (evaluate G (y.child i)) := by
  cases y with
  | mk ι A w =>
    rw [evaluate, PSet.mem_def]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨i, h, hi⟩ => ⟨⟨i, h⟩, hi⟩⟩

theorem evaluate_check (G : PFilter P) (x : PSet.{u}) :
    PSet.Equiv (evaluate G (check x)) x := by
  induction x with
  | mk ι A ih =>
    rw [check_mk, evaluate, PSet.equiv_iff]
    exact ⟨fun i => ⟨i.val, ih i.val⟩, fun i => ⟨⟨i, accept_top G⟩, ih i⟩⟩

noncomputable def memTest (x y : Name P) : Set P :=
  joinTest fun j : y.Index => y.weight j ⊓ (x =ᴮ y.child j)

noncomputable def subsetTest (x y : Name P) : Set P :=
  joinTest fun i : x.Index => x.weight i ⊓ (x.child i ∈ᴮ y)ᶜ

theorem dense_memTest (x y : Name P) : Dense (memTest x y) := dense_joinTest _
theorem dense_subsetTest (x y : Name P) : Dense (subsetTest x y) := dense_joinTest _

/-- Ground data for external atomic evaluation. This is not a ZFC model. -/
structure Base (P : Type u) [Preorder P] where
  names : Set (Name P)
  children : ∀ x ∈ names, ∀ i : x.Index, x.child i ∈ names
  sets : Set (Set P)

namespace Base

variable (M : Base P)

/-- Only ground sets and the tests from pairs of ground names are used. -/
noncomputable def requirements : Set (Set P) :=
  M.sets ∪ (fun z : Name P × Name P => memTest z.1 z.2) '' (M.names ×ˢ M.names) ∪
    (fun z : Name P × Name P => subsetTest z.1 z.2) '' (M.names ×ˢ M.names)

theorem countable_requirements (hn : M.names.Countable) (hs : M.sets.Countable) :
    M.requirements.Countable :=
  (hs.union ((hn.prod hn).image _)).union ((hn.prod hn).image _)

theorem exists_generic_for (p : P) (hn : M.names.Countable) (hs : M.sets.Countable) :
    ∃ G : PFilter P, p ∈ G ∧ GenericFor G M.requirements :=
  exists_generic p (M.countable_requirements hn hs)

theorem generic_for_sets (hg : GenericFor G M.requirements) : GenericFor G M.sets :=
  fun D hD => hg D (.inl (.inl hD))

theorem mem_test_met (hg : GenericFor G M.requirements)
    {x y : Name P} (hx : x ∈ M.names) (hy : y ∈ M.names) : Meets G (memTest x y) :=
  hg _ (.inl (.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩)) (dense_memTest x y)

theorem subset_test_met (hg : GenericFor G M.requirements)
    {x y : Name P} (hx : x ∈ M.names) (hy : y ∈ M.names) : Meets G (subsetTest x y) :=
  hg _ (.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩) (dense_subsetTest x y)

theorem accept_mem (hg : GenericFor G M.requirements)
    {x y : Name P} (hx : x ∈ M.names) (hy : y ∈ M.names) :
    Accept G (x ∈ᴮ y) ↔
      ∃ j : y.Index, Accept G (y.weight j) ∧ Accept G (x =ᴮ y.child j) := by
  rw [mem_eq_iSup, accept_iSup (M.mem_test_met hg hx hy)]
  simp only [accept_inf]

theorem accept_subset (hg : GenericFor G M.requirements)
    {x y : Name P} (hx : x ∈ M.names) (hy : y ∈ M.names) :
    Accept G (⨅ i : x.Index, x.weight i ⇨ (x.child i ∈ᴮ y)) ↔
      ∀ i : x.Index, Accept G (x.weight i) → Accept G (x.child i ∈ᴮ y) :=
  accept_forall_imp (M.subset_test_met hg hx hy)

theorem accept_eq (hg : GenericFor G M.requirements)
    {x y : Name P} (hx : x ∈ M.names) (hy : y ∈ M.names) :
    Accept G (x =ᴮ y) ↔
      (∀ i : x.Index, Accept G (x.weight i) → Accept G (x.child i ∈ᴮ y)) ∧
      (∀ j : y.Index, Accept G (y.weight j) → Accept G (y.child j ∈ᴮ x)) := by
  rw [← M.accept_subset hg hx hy, ← M.accept_subset hg hy hx, ← accept_inf]
  cases x with
  | mk ι A w =>
    cases y with
    | mk κ B v =>
      change Accept G _ ↔ Accept G ((⨅ i : ι, w i ⇨ (A i ∈ᴮ BVSet.mk κ B v)) ⊓
        (⨅ j : κ, v j ⇨ (B j ∈ᴮ BVSet.mk ι A w)))
      simp only [bvEq_mk, mem_mk]
      simp_rw [bvEq_symm (B _)]

private theorem evaluate_equiv_iff (x y : Name P) :
    PSet.Equiv (evaluate G x) (evaluate G y) ↔
      (∀ i : x.Index, Accept G (x.weight i) → evaluate G (x.child i) ∈ evaluate G y) ∧
      (∀ j : y.Index, Accept G (y.weight j) → evaluate G (y.child j) ∈ evaluate G x) := by
  cases x with
  | mk ι A w =>
    cases y with
    | mk κ B v =>
      rw [evaluate, evaluate, PSet.Equiv.ext]
      exact ⟨fun h => ⟨fun i hi => h.1 ⟨i, hi⟩, fun j hj => h.2 ⟨j, hj⟩⟩,
        fun h => ⟨fun i => h.1 i.val i.property, fun j => h.2 j.val j.property⟩⟩

/-- Atomic truth for equality, restricted to the names of the given base. -/
theorem truth_eq (hg : GenericFor G M.requirements)
    {x y : Name P} (hx : x ∈ M.names) (hy : y ∈ M.names) :
    PSet.Equiv (evaluate G x) (evaluate G y) ↔ Accept G (x =ᴮ y) := by
  induction x generalizing y with
  | mk ι A w ih =>
    rw [evaluate_equiv_iff, M.accept_eq hg hx hy]
    apply and_congr
    · refine forall_congr' fun i => imp_congr_right fun _ => ?_
      rw [mem_evaluate, M.accept_mem hg (M.children _ hx i) hy]
      exact exists_congr fun j => and_congr_right fun _ =>
        ih i (M.children _ hx i) (M.children _ hy j)
    · refine forall_congr' fun j => imp_congr_right fun _ => ?_
      rw [mem_evaluate, M.accept_mem hg (M.children _ hy j) hx]
      refine exists_congr fun i => and_congr_right fun _ => ?_
      rw [PSet.Equiv.comm, bvEq_symm]
      exact ih i (M.children _ hx i) (M.children _ hy j)

/-- Atomic truth for membership in the evaluated universe. -/
theorem truth_mem (hg : GenericFor G M.requirements)
    {x y : Name P} (hx : x ∈ M.names) (hy : y ∈ M.names) :
    evaluate G x ∈ evaluate G y ↔ Accept G (x ∈ᴮ y) := by
  rw [mem_evaluate, M.accept_mem hg hx hy]
  exact exists_congr fun j => and_congr_right fun _ => M.truth_eq hg hx (M.children _ hy j)

/-- Simultaneous realization of both atomic truth lemmas with an external
filter extending any specified condition. -/
theorem exists_evaluation (p : P) (hn : M.names.Countable) (hs : M.sets.Countable) :
    ∃ G : PFilter P, p ∈ G ∧ GenericFor G M.sets ∧
      ∀ x ∈ M.names, ∀ y ∈ M.names,
        (PSet.Equiv (evaluate G x) (evaluate G y) ↔ Accept G (x =ᴮ y)) ∧
        (evaluate G x ∈ evaluate G y ↔ Accept G (x ∈ᴮ y)) := by
  obtain ⟨G, hp, hg⟩ := M.exists_generic_for p hn hs
  exact ⟨G, hp, M.generic_for_sets hg, fun _ hx _ hy =>
    ⟨M.truth_eq hg hx hy, M.truth_mem hg hx hy⟩⟩

end Base

/-- Conditions which refine q or preclude q. -/
def conditionTest (q : P) : Set P := {p | p ≤ q ∨ ¬ Compatible p q}

theorem dense_conditionTest (q : P) : Dense (conditionTest q) := by
  intro p
  by_cases h : Compatible p q
  · obtain ⟨r, hrp, hrq⟩ := h
    exact ⟨r, Or.inl hrq, hrp⟩
  · exact ⟨p, Or.inr h, le_rfl⟩

theorem accept_value_iff {q : P} (hm : Meets G (conditionTest q)) :
    Accept G (value q) ↔ q ∈ G := by
  constructor
  · rintro ⟨p, hp, hpq⟩
    obtain ⟨s, hs, hsg⟩ := hm
    rcases hs with h | h
    · exact PFilter.mem_of_le h hsg
    obtain ⟨r, _, hrp, hrs⟩ := G.directed p hp s hsg
    obtain ⟨t, htr, htq⟩ := value_le_value.mp hpq r hrp
    exact (h ⟨t, htr.trans hrs, htq⟩).elim
  · exact fun h => ⟨q, h, le_rfl⟩

theorem evaluate_generic_mem {q : P} (hm : Meets G (conditionTest q)) :
    code q ∈ evaluate G (generic P) ↔ q ∈ G := by
  rw [mem_evaluate, generic]
  constructor
  · rintro ⟨p, hp, he⟩
    change PSet.Equiv (code q) (evaluate G (check (code p))) at he
    have h := code_injective (he.trans (evaluate_check G (code p)))
    exact (accept_value_iff hm).mp (h.symm ▸ (show Accept G (value p) from hp))
  · exact fun h => ⟨q, (accept_value_iff hm).mpr h, (evaluate_check G (code q)).symm⟩

/-- The canonical name evaluates exactly to the external filter if the
specified collection includes every ground test for an individual condition. -/
theorem evaluate_generic {sets : Set (Set P)} (hg : GenericFor G sets)
    (hc : ∀ q : P, conditionTest q ∈ sets) :
    PSet.Equiv (evaluate G (generic P)) (family (G : Set P)) := by
  have h (q : P) := accept_value_iff (hg _ (hc q) (dense_conditionTest q))
  rw [generic, evaluate, family, PSet.equiv_iff]
  exact ⟨fun i => ⟨⟨i.val, (h i.val).mp i.property⟩, evaluate_check G (code i.val)⟩,
    fun i => ⟨⟨i.val, (h i.val).mpr i.property⟩, evaluate_check G (code i.val)⟩⟩

/-- For an externally countable forcing we can also adjoin all tests for
individual conditions without losing countability. -/
theorem Base.exists_evaluation_with_generic [Countable P] (M : Base P) (p : P)
    (hn : M.names.Countable) (hs : M.sets.Countable) :
    ∃ G : PFilter P, p ∈ G ∧ GenericFor G M.sets ∧
      PSet.Equiv (evaluate G (generic P)) (family (G : Set P)) ∧
      ∀ x ∈ M.names, ∀ y ∈ M.names,
        (PSet.Equiv (evaluate G x) (evaluate G y) ↔ Accept G (x =ᴮ y)) ∧
        (evaluate G x ∈ evaluate G y ↔ Accept G (x ∈ᴮ y)) := by
  obtain ⟨G, hp, hg⟩ := exists_generic p
    ((M.countable_requirements hn hs).union (Set.countable_range (conditionTest (P := P))))
  have h : GenericFor G M.requirements := fun D hd => hg D (Or.inl hd)
  exact ⟨G, hp, M.generic_for_sets h, evaluate_generic hg (fun q => Or.inr ⟨q, rfl⟩),
    fun _ hx _ hy => ⟨M.truth_eq h hx hy, M.truth_mem h hx hy⟩⟩

end Michael.Forcing.External
