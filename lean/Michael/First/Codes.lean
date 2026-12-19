module

public import Michael.Topology
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# The space of codes for perfect compacta in §2

A code is a sequence of finite levels, each with the discrete topology.
Coherence is required between all pairs of levels. The adjacent-level
form implies this condition by induction. We use a finite intersection
argument to recover a branch through each node.
-/

@[expose] public section

open Set Topology TopologicalSpace Filter

namespace Michael.First

abbrev Node (m : ℕ) := Fin m → ℕ

/-- The first `m` digits in their original order. -/
def seg (m : ℕ) (x : B) : Node m := fun i => x i

theorem continuous_seg (m : ℕ) : Continuous (seg m) :=
  continuous_pi fun i => continuous_apply i.val

theorem seg_eq_iff {m : ℕ} {x y : B} :
    seg m x = seg m y ↔ ∀ i < m, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.isLt⟩

/-- A neighborhood in a countable product contains a prefix neighborhood. -/
theorem prefix_nhds {E : ℕ → Type*} [∀ n, TopologicalSpace (E n)]
    {x : ∀ n, E n} {U : Set (∀ n, E n)} (hU : U ∈ 𝓝 x) :
    ∃ m : ℕ, ∀ y : ∀ n, E n, (∀ i < m, y i = x i) → y ∈ U := by
  simp only [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hsub⟩ := hU
  refine ⟨I.sup id + 1, ?_⟩
  intro y hy
  apply hsub
  intro i hi
  rw [hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.mp hi)))]
  exact mem_of_mem_nhds (ht i)

/-- A finite level. The wrapper ensures that its topology is discrete. -/
structure Level (m : ℕ) where
  nodes : Finset (Node m)

instance (m : ℕ) : Countable (Level m) :=
  (show Function.Injective (@Level.nodes m) from fun ⟨_⟩ ⟨_⟩ e => by cases e; rfl).countable

instance (m : ℕ) : TopologicalSpace (Level m) := ⊥
instance (m : ℕ) : DiscreteTopology (Level m) := ⟨rfl⟩

abbrev Code := ∀ m, Level m

/-- Restriction of a longer word. -/
def cut {m n : ℕ} (h : m ≤ n) (v : Node n) : Node m :=
  fun i => v (Fin.castLE h i)

def Projects {m n : ℕ} (h : m ≤ n) (s : Level m) (t : Level n) : Prop :=
  ∀ u, u ∈ s.nodes ↔ ∃ v ∈ t.nodes, cut h v = u

def Coherent (L : Code) : Prop :=
  ∀ m n, ∀ h : m ≤ n, Projects h (L m) (L n)

theorem coherent_iff (L : Code) :
    Coherent L ↔ ∀ m, Projects (Nat.le_succ m) (L m) (L (m + 1)) := by
  refine ⟨fun h m => h m _ _, ?_⟩
  intro hs m n h
  induction n, h using Nat.le_induction with
  | base =>
      intro u
      exact ⟨fun hu => ⟨u, hu, rfl⟩, by rintro ⟨v, hv, rfl⟩; exact hv⟩
  | succ n h ih =>
      intro u
      constructor
      · intro hu
        obtain ⟨v, hv, rfl⟩ := (ih u).mp hu
        obtain ⟨w, hw, rfl⟩ := (hs n v).mp hv
        exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact (ih _).mpr ⟨cut (Nat.le_succ n) w, (hs n _).mpr ⟨w, hw, rfl⟩, rfl⟩

def branches (L : Code) : Set B := {x | ∀ n, seg n x ∈ (L n).nodes}

theorem isClosed_branches (L : Code) : IsClosed (branches L) := by
  unfold branches
  rw [ofPred_forall]
  exact isClosed_iInter fun n =>
    (isClosed_discrete {u | u ∈ (L n).nodes}).preimage (continuous_seg n)

/-- The extra zero is for padding a finite word during the finite
intersection argument. -/
private def digits (L : Code) (n : ℕ) : Set ℕ :=
  insert 0 ((fun u : Node (n+1) => u (Fin.last n)) '' (L (n+1)).nodes)

private theorem compact_digits (L : Code) :
    IsCompact {x : B | ∀ n, x n ∈ digits L n} :=
  isCompact_pi_infinite (X := fun _ : ℕ => ℕ) (s := digits L)
    fun n => (((L (n+1)).nodes.finite_toSet.image _).insert 0).isCompact

theorem compact_branches (L : Code) : IsCompact (branches L) :=
  (compact_digits L).of_isClosed_subset (isClosed_branches L)
    fun x hx n => Or.inr ⟨seg (n+1) x, hx _, rfl⟩

private def pad {n : ℕ} (u : Node n) : B := fun i => if h : i < n then u ⟨i, h⟩ else 0

private theorem seg_pad {m n : ℕ} (h : m ≤ n) (u : Node n) :
    seg m (pad u) = cut h u := by
  funext i
  simp only [seg, pad, dite_eq_left (i.isLt.trans_le h)]
  rfl

private theorem pad_mem {L : Code} (hL : Coherent L) {n : ℕ} {v : Node n}
    (hv : v ∈ (L n).nodes) : ∀ j, pad v j ∈ digits L j := by
  intro j
  by_cases h : j < n
  · right
    exact ⟨seg (j+1) (pad v), (hL (j+1) n h _).mpr ⟨v, hv, (seg_pad h v).symm⟩, rfl⟩
  · left
    exact dite_eq_right h

/-- A coherent code realizes every listed word by an infinite branch. -/
theorem branch_through {L : Code} (hL : Coherent L) {m : ℕ} {u : Node m}
    (hu : u ∈ (L m).nodes) : ∃ x ∈ branches L, seg m x = u := by
  let F : ℕ → Set B := fun j => {x | seg j x ∈ (L j).nodes}
  have hF : ∀ j, IsClosed (F j) := fun j =>
    (isClosed_discrete {v | v ∈ (L j).nodes}).preimage (continuous_seg j)
  have hK := (compact_digits L).inter_right
    ((isClosed_discrete {u}).preimage (continuous_seg m))
  have hfin : ∀ I : Finset ℕ,
      (({x : B | ∀ j, x j ∈ digits L j} ∩ seg m ⁻¹' {u}) ∩ ⋂ j ∈ I, F j).Nonempty := by
    intro I
    let n := max m (I.sup id)
    have hmn : m ≤ n := le_max_left _ _
    obtain ⟨v, hv, hvu⟩ := (hL m n hmn u).mp hu
    refine ⟨pad v, ⟨pad_mem hL hv, (seg_pad hmn v).trans hvu⟩, ?_⟩
    apply mem_iInter₂.mpr
    intro j hj
    have hjn : j ≤ n := (Finset.le_sup (f := id) hj).trans (le_max_right _ _)
    exact (hL j n hjn _).mpr ⟨v, hv, (seg_pad hjn v).symm⟩
  obtain ⟨x, ⟨_, hx⟩, hx'⟩ := hK.inter_iInter_nonempty F hF hfin
  exact ⟨x, fun j => mem_iInter.mp hx' j, hx⟩

theorem mem_level_iff {L : Code} (hL : Coherent L) {m : ℕ} {u : Node m} :
    u ∈ (L m).nodes ↔ ∃ x ∈ branches L, seg m x = u :=
  ⟨branch_through hL, by rintro ⟨x, hx, rfl⟩; exact hx m⟩

/-- The levels of a compact subset of Baire space. -/
noncomputable def levels {T : Set B} (hT : IsCompact T) : Code :=
  fun m => ⟨(hT.image (continuous_seg m)).finite_of_discrete.toFinset⟩

theorem mem_levels {T : Set B} (hT : IsCompact T) {m : ℕ} {u : Node m} :
    u ∈ (levels hT m).nodes ↔ ∃ x ∈ T, seg m x = u :=
  Set.Finite.mem_toFinset _

theorem coherent_levels {T : Set B} (hT : IsCompact T) : Coherent (levels hT) := by
  intro m n h u
  constructor
  · intro hu
    obtain ⟨x, hx, rfl⟩ := (mem_levels hT).mp hu
    exact ⟨seg n x, (mem_levels hT).mpr ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_levels hT).mp hv
    exact (mem_levels hT).mpr ⟨x, hx, rfl⟩

theorem branches_levels {T : Set B} (hT : IsCompact T) : branches (levels hT) = T := by
  ext x
  constructor
  · intro hx
    apply hT.isClosed.closure_subset
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨m, hm⟩ := prefix_nhds (hU.mem_nhds hxU)
    obtain ⟨y, hy, hyx⟩ := (mem_levels hT).mp (hx m)
    exact ⟨y, hm y (seg_eq_iff.mp hyx), hy⟩
  · exact fun hx m => (mem_levels hT).mpr ⟨x, hx, rfl⟩

theorem level_ext {m : ℕ} {s t : Level m} (h : ∀ u, u ∈ s.nodes ↔ u ∈ t.nodes) :
    s = t := by
  obtain ⟨s⟩ := s
  obtain ⟨t⟩ := t
  exact congrArg Level.mk (Finset.ext h)

theorem coherent_ext {L L' : Code} (h : Coherent L) (h' : Coherent L')
    (he : branches L = branches L') : L = L' := by
  funext m
  apply level_ext
  intro u
  rw [mem_level_iff h, mem_level_iff h', he]

/-- The closed constraints on levels, including nonemptiness. -/
def Valid (a : B) (L : Code) : Prop :=
  Coherent L ∧ ∀ m, (L m).nodes.Nonempty ∧ ∀ u ∈ (L m).nodes, seg m a ≤ u

theorem isClosed_valid (a : B) : IsClosed {L | Valid a L} := by
  have eq : {L | Valid a L} =
      {L : Code | ∀ m, Projects (Nat.le_succ m) (L m) (L (m+1))} ∩
      {L : Code | ∀ m, (L m).nodes.Nonempty ∧ ∀ u ∈ (L m).nodes, seg m a ≤ u} := by
    ext L
    exact and_congr (coherent_iff L) Iff.rfl
  rw [eq, ofPred_forall, ofPred_forall]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro m
    exact (isClosed_discrete {p : Level m × Level (m+1) | Projects (Nat.le_succ m) p.1 p.2})
      |>.preimage ((continuous_apply m).prodMk (continuous_apply (m+1)))
  · apply isClosed_iInter
    intro m
    exact (isClosed_discrete {s : Level m |
      s.nodes.Nonempty ∧ ∀ u ∈ s.nodes, seg m a ≤ u}).preimage (continuous_apply m)

theorem valid_iff {a : B} {L : Code} (hL : Coherent L) :
    Valid a L ↔ (branches L).Nonempty ∧ ∀ x ∈ branches L, a ≤ x := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (h.2 0).1
    obtain ⟨x, hx, _⟩ := branch_through hL hu
    exact ⟨⟨x, hx⟩, fun y hy n => (h.2 (n+1)).2 _ (hy _) (Fin.last n)⟩
  · rintro ⟨⟨x, hx⟩, hb⟩
    refine ⟨hL, fun m => ⟨⟨_, hx m⟩, ?_⟩⟩
    intro u hu
    obtain ⟨y, hy, rfl⟩ := branch_through hL hu
    exact fun i => hb y hy i

/-- Each node has two distinct extensions at some greater level. -/
def Splits (L : Code) : Prop :=
  ∀ m, ∀ u : Node m, ∃ n, ∃ h : m < n, u ∈ (L m).nodes →
    ∃ v ∈ (L n).nodes, ∃ w ∈ (L n).nodes, cut h.le v = u ∧ cut h.le w = u ∧ v ≠ w

theorem isGδ_splits : IsGδ {L | Splits L} := by
  unfold Splits
  rw [ofPred_forall]
  apply IsGδ.iInter
  intro m
  rw [ofPred_forall]
  apply IsGδ.iInter_of_isOpen
  intro u
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro n
  rw [ofPred_exists]
  apply isOpen_iUnion
  intro h
  exact (isOpen_discrete {p : Level m × Level n | u ∈ p.1.nodes →
      ∃ v ∈ p.2.nodes, ∃ w ∈ p.2.nodes, cut h.le v = u ∧ cut h.le w = u ∧ v ≠ w})
    |>.preimage ((continuous_apply m).prodMk (continuous_apply n))

theorem splits_iff {L : Code} (hL : Coherent L) : Splits L ↔ Perfect (branches L) := by
  constructor
  · intro hs
    refine ⟨isClosed_branches L, preperfect_iff_nhds.mpr ?_⟩
    intro x hx U hU
    obtain ⟨m, hm⟩ := prefix_nhds hU
    obtain ⟨n, hmn, hsplit⟩ := hs m (seg m x)
    obtain ⟨v, hv, w, hw, hvx, hwx, hne⟩ := hsplit (hx m)
    obtain ⟨y, hy, rfl⟩ := branch_through hL hv
    obtain ⟨z, hz, rfl⟩ := branch_through hL hw
    by_cases he : y = x
    · refine ⟨z, ⟨hm z (seg_eq_iff.mp (show seg m z = seg m x from hwx)), hz⟩, ?_⟩
      intro he'
      exact hne (congrArg (seg n) (he.trans he'.symm))
    · exact ⟨y, ⟨hm y (seg_eq_iff.mp (show seg m y = seg m x from hvx)), hy⟩, he⟩
  · intro hp m u
    by_cases hu : u ∈ (L m).nodes
    · obtain ⟨x, hx, rfl⟩ := branch_through hL hu
      have ho := (isOpen_discrete {seg m x}).preimage (continuous_seg m)
      obtain ⟨y, ⟨hyx, hy⟩, hne⟩ :=
        preperfect_iff_nhds.mp hp.acc x hx _ (ho.mem_nhds rfl)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      let n := max m j + 1
      have hmn : m < n := Nat.lt_succ_of_le (le_max_left _ _)
      have hjn : j < n := Nat.lt_succ_of_le (le_max_right _ _)
      exact ⟨n, hmn, fun _ => ⟨seg n y, hy n, seg n x, hx n, hyx, rfl,
        fun e => hj (seg_eq_iff.mp e j hjn)⟩⟩
    · exact ⟨m+1, Nat.lt_succ_self _, fun h => (hu h).elim⟩

/-- The Polish parameter space X from §2. -/
def perfectCodes (a : B) : Set Code := {L | Valid a L} ∩ {L | Splits L}

theorem isGδ_perfectCodes (a : B) : IsGδ (perfectCodes a) :=
  (isClosed_valid a).isGδ.inter isGδ_splits

instance (a : B) : PolishSpace (perfectCodes a) := (isGδ_perfectCodes a).polishSpace

theorem mem_perfectCodes_iff {a : B} {L : Code} :
    L ∈ perfectCodes a ↔ Coherent L ∧ (branches L).Nonempty ∧
      (∀ x ∈ branches L, a ≤ x) ∧ Perfect (branches L) := by
  constructor
  · rintro ⟨hv, hs⟩
    exact ⟨hv.1, ((valid_iff hv.1).mp hv).1, ((valid_iff hv.1).mp hv).2,
      (splits_iff hv.1).mp hs⟩
  · rintro ⟨hc, hn, hb, hp⟩
    exact ⟨(valid_iff hc).mpr ⟨hn, hb⟩, (splits_iff hc).mpr hp⟩

/-- Every nonempty perfect compactum in the upper cone has exactly one code. -/
theorem existsUnique_code {a : B} {T : Set B} (hT : IsCompact T) (hne : T.Nonempty)
    (hb : ∀ x ∈ T, a ≤ x) (hp : Perfect T) :
    ∃! L : Code, L ∈ perfectCodes a ∧ branches L = T := by
  have hc := coherent_levels hT
  refine ⟨levels hT, ⟨mem_perfectCodes_iff.mpr ⟨hc, ?_⟩, branches_levels hT⟩, ?_⟩
  · rw [branches_levels hT]
    exact ⟨hne, hb, hp⟩
  · intro L hL
    exact coherent_ext hL.1.1.1 hc (hL.2.trans (branches_levels hT).symm)

/-- In coherent codes equality at a level implies equality at every lower level. -/
theorem eq_lower {L L' : Code} (h : Coherent L) (h' : Coherent L') {m n : ℕ}
    (hmn : m ≤ n) (he : L n = L' n) : L m = L' m := by
  apply level_ext
  intro u
  rw [h m n hmn u, h' m n hmn u, he]

def levelSet (a : B) (m : ℕ) (s : Level m) : Set (perfectCodes a) :=
  {L | L.val m = s}

theorem isClopen_levelSet (a : B) (m : ℕ) (s : Level m) : IsClopen (levelSet a m s) :=
  (isClopen_discrete {s}).preimage ((continuous_apply m).comp continuous_subtype_val)

/-- Fixing one level gives a basis of clopen sets. -/
theorem levelSet_basis (a : B) :
    IsTopologicalBasis {U | ∃ m, ∃ s : Level m, U = levelSet a m s} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨m, s, rfl⟩
    exact (isClopen_levelSet a m s).isOpen
  intro L U hLU hU
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).mp (hU.mem_nhds hLU)
  obtain ⟨n, hn⟩ := prefix_nhds hV
  refine ⟨levelSet a n (L.val n), ⟨n, _, rfl⟩, rfl, ?_⟩
  intro M hM
  apply hVU
  exact hn M.val fun m hm => eq_lower M.property.1.1 L.property.1.1 hm.le hM

end Michael.First
