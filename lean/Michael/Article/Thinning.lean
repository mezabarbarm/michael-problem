module
public import Michael.Article.Splitting
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Card

/-! # Simultaneous narrowing of the colors in a splitting scheme -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace Michael.Article.Splitting

variable {Y : ℕ → Type*} [∀ i, Finite (Y i)] [∀ i, TopologicalSpace (Y i)]
  [∀ i, DiscreteTopology (Y i)]

theorem child_color {c : B → ∀ i, Y i} {x : Locations} (hc : Colors c x)
    (w : B) (ht : Tendsto w atTop atTop) :
    ∃ v : Addr → ∀ i, Y i, (∀ s n, ∃ j ≥ n, ∀ i, w i ≤ n → v (j :: s) i = v s i) ∧
      ∀ s j i, i < j → v (j :: s) i = c (x (j :: s)) i := by
  have sub (s : Addr) := (isCompact_univ (X := ∀ i, Y i)).tendsto_subseq
    (fun j => mem_univ (c (x (j :: s))))
  choose v _ φ hφ hv using sub
  have edge (s : Addr) (j i : ℕ) (hi : i < j) :
      v (j :: s) i = c (x (j :: s)) i := by
    have h := tendsto_pi_nhds.mp (hv (j :: s)) i
    obtain ⟨a,ha⟩ := (h.eventually
      ((isOpen_discrete {v (j :: s) i}).eventually_mem (mem_singleton _))).exists
    exact (show c (x (φ (j :: s) a :: j :: s)) i = _ from ha).symm.trans
      (hc s j _ (List.suffix_cons _ _) i hi)
  refine ⟨v,?_,edge⟩
  intro s n
  obtain ⟨m, hm⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (n+1)))
  have he : ∀ᶠ l in atTop, ∀ i ∈ {i : ℕ | i < m}, c (x (φ s l :: s)) i = v s i := by
    apply (eventually_all_finite (finite_lt_nat m)).mpr
    intro i _
    exact (tendsto_pi_nhds.mp (hv s) i).eventually
      ((isOpen_discrete {v s i}).eventually_mem (mem_singleton _))
  obtain ⟨l,hl,h⟩ := ((eventually_ge_atTop (max n m)).and he).exists
  have hj := hl.trans ((hφ s).id_le l)
  refine ⟨φ s l,(le_max_left _ _).trans hj,?_⟩
  intro i hi
  have him : i < m := lt_of_not_ge (fun h' => by have := hm i h'; omega)
  exact (edge _ _ _ (him.trans_le ((le_max_right _ _).trans hj))).trans (h i him)

theorem sparse {c : B → ∀ i, Y i} {x : Locations} (hc : Colors c x)
    (w : B) (hw : ∀ i, 0 < w i) (ht : Tendsto w atTop atTop) :
    ∃ T : Set Addr, Rich T ∧ ∃ S : ∀ i, Set (Y i), (∀ i, (S i).ncard ≤ w i) ∧
      ∀ s j, j :: s ∈ T → ∀ i < j, c (x (j :: s)) i ∈ S i := by
  obtain ⟨v,h,edge⟩ := child_color hc w ht
  choose J hJ good using h
  let par (n : ℕ) := (Nat.unpair n).1
  have prev (n : ℕ) : par n ≤ n := by
    simpa [par] using Nat.left_le_pair (Nat.unpair n).1 (Nat.unpair n).2
  let s : ℕ → Addr := Nat.strongRec fun n rec =>
    match n with
    | 0 => []
    | k+1 =>
      let t := rec (par k) (Nat.lt_succ_of_le (prev k))
      J t (k+1) :: t
  have start : s 0 = [] := by unfold s; rw [Nat.strongRec_eq]
  have step (n : ℕ) : s (n+1) = J (s (par n)) (n+1) :: s (par n) := by
    unfold s
    rw [Nat.strongRec_eq]
  have rich : Rich (range s) := by
    refine ⟨⟨0,start⟩,?_⟩
    rintro _ ⟨m,rfl⟩ n
    let l := Nat.pair m n
    have eq : par l = m := by simp [par,l]
    exact ⟨J (s m) (l+1),(Nat.right_le_pair m n).trans ((Nat.le_succ l).trans (hJ _ _)),
      l+1,by rw [step,eq]⟩
  let S (i : ℕ) := (fun n => v (s n) i) '' (↑(Finset.range (w i)) : Set ℕ)
  have mem (i n : ℕ) : v (s n) i ∈ S i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < w i
      · exact mem_image_of_mem _ (Finset.mem_range.mpr hn)
      obtain _ | n := n
      · exact (hn (hw _)).elim
      rw [step,good _ _ _ (le_of_not_gt hn)]
      exact ih _ (Nat.lt_succ_of_le (prev n))
  refine ⟨range s,rich,S,fun i => ?_,?_⟩
  · exact (ncard_image_le (Finset.finite_toSet _)).trans
      (by rw [Set.ncard_coe_finset,Finset.card_range])
  · rintro t j ⟨n,e⟩ i hi
    rw [← edge t j i hi,← e]
    exact mem i n

end Michael.Article.Splitting
end
