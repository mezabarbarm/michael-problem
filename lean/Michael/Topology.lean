module

public import Michael.Combinatorics
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Topology.Compactness.Lindelof

/-!
# The two topological ingredients of §1

The Baire space `B` has its product topology. We use a single natural
number to bound a finite exceptional prefix, in place of fixing that
prefix exactly. No separation axiom is assumed on the Lindelöf factor.
-/

@[expose] public section

open Set

namespace Michael

/-- Every compact subset of Baire space has a pointwise upper bound.
The statement includes the empty compactum. -/
theorem compact_bounded {C : Set B} (hC : IsCompact C) :
    ∃ h : B, ∀ x ∈ C, x ≤ h := by
  have hb : ∀ n : ℕ, BddAbove ((fun x : B => x n) '' C) :=
    fun n => (hC.image (continuous_apply n)).finite_of_discrete.bddAbove
  choose h hh using hb
  exact ⟨h, fun x hx n => hh n (mem_image_of_mem _ hx)⟩

/-- The box of functions dominated coordinatewise by `h` is compact. -/
theorem compact_box (h : B) : IsCompact {x : B | x ≤ h} := by
  have hc := isCompact_pi_infinite (X := fun _ : ℕ => ℕ)
    (s := fun n => {m | m < h n + 1}) (fun n => (finite_lt_nat _).isCompact)
  convert hc using 1
  ext x
  change (∀ n, x n ≤ h n) ↔ ∀ n, x n < h n + 1
  simp only [Nat.lt_succ_iff]

private def tailPairs (N : ℕ) : Set (B × B) :=
  ⋂ n : ℕ, {p | N ≤ n → p.1 n ≤ p.2 n}

private theorem closed_tailPairs (N : ℕ) : IsClosed (tailPairs N) := by
  apply isClosed_iInter
  intro n
  let e : B × B → ℕ × ℕ := fun p => (p.1 n, p.2 n)
  have he : Continuous e :=
    ((continuous_apply n).comp continuous_fst).prodMk
      ((continuous_apply n).comp continuous_snd)
  exact (isClosed_discrete {v : ℕ × ℕ | N ≤ n → v.1 ≤ v.2}).preimage he

/-- The eventual lower cone of a compact set is σ-compact. -/
theorem isSigmaCompact_downStar {C : Set B} (hC : IsCompact C) :
    IsSigmaCompact (downStar C) := by
  obtain ⟨h, hh⟩ := compact_bounded hC
  let F : ℕ × ℕ → Set B := fun p =>
    Prod.fst '' (({z : B | z ≤ fun n => max p.2 (h n)} ×ˢ C) ∩ tailPairs p.1)
  have hF : ∀ p, IsCompact (F p) := by
    intro p
    exact (((compact_box _).prod hC).inter_right (closed_tailPairs _)).image continuous_fst
  have hEq : downStar C = ⋃ p, F p := by
    ext x
    constructor
    · rintro ⟨y, hy, N, hN⟩
      obtain ⟨k, hk⟩ := ((finite_lt_nat N).image x).bddAbove
      refine mem_iUnion.mpr ⟨(N, k), (x, y), ⟨⟨?_, hy⟩, mem_iInter.mpr hN⟩, rfl⟩
      intro n
      rcases lt_or_ge n N with hn | hn
      · exact (hk (mem_image_of_mem x hn)).trans (le_max_left _ _)
      · exact (hN n hn).trans ((hh y hy n).trans (le_max_right _ _))
    · intro hx
      obtain ⟨p, ⟨z, y⟩, ⟨⟨_, hy⟩, hzy⟩, rfl⟩ := mem_iUnion.mp hx
      exact ⟨y, hy, p.1, fun n hn => mem_iInter.mp hzy n hn⟩
  rw [hEq]
  exact isSigmaCompact_iUnion_of_isCompact _ hF

section Product

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A Lindelöf space times a compact set is Lindelöf. -/
theorem lindelof_prod_compact [LindelofSpace X] {K : Set Y} (hK : IsCompact K) :
    IsLindelof ((univ : Set X) ×ˢ K) := by
  apply isLindelof_of_countable_subcover
  intro ι U hU hcov
  have tube : ∀ x : X, ∃ (t : Set ι) (V : Set X), t.Countable ∧
      IsOpen V ∧ x ∈ V ∧ V ×ˢ K ⊆ ⋃ i ∈ t, U i := by
    intro x
    have hsub : ({x} : Set X) ×ˢ K ⊆ ⋃ i, U i :=
      fun p hp => hcov ⟨mem_univ _, hp.2⟩
    obtain ⟨t, ht, hts⟩ :=
      (isCompact_singleton.prod hK).isLindelof.elim_countable_subcover U hU hsub
    have ho : IsOpen (⋃ i ∈ t, U i) :=
      isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
    obtain ⟨V, W, hV, _, hx, hW, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton hK ho hts
    exact ⟨t, V, ht, hV, hx rfl, fun p hp => hVW ⟨hp.1, hW hp.2⟩⟩
  choose t V ht hV hx hsub using tube
  obtain ⟨S, hS, hSV⟩ := isLindelof_univ.elim_countable_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨⋃ x ∈ S, t x, hS.biUnion_iff.mpr (fun x _ => ht x), ?_⟩
  intro p hp
  obtain ⟨x, hxS, hxV⟩ := mem_iUnion₂.mp (hSV hp.1)
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp (hsub x (show p ∈ V x ×ˢ K from ⟨hxV, hp.2⟩))
  exact mem_biUnion (mem_biUnion hxS hi) hpi

/-- The product statement extends to σ-compact sets. -/
theorem lindelof_prod_sigmaCompact [LindelofSpace X] {S : Set Y} (hS : IsSigmaCompact S) :
    IsLindelof ((univ : Set X) ×ˢ S) := by
  obtain ⟨K, hK, rfl⟩ := hS
  rw [prod_iUnion]
  exact isLindelof_iUnion fun n => lindelof_prod_compact (hK n)

/-- The Lindelöf domains used to define and compare ranks. -/
theorem lindelof_prod_downStar [LindelofSpace X] {C : Set B} (hC : IsCompact C) :
    IsLindelof ((univ : Set X) ×ˢ downStar C) :=
  lindelof_prod_sigmaCompact (isSigmaCompact_downStar hC)

end Product
end Michael
