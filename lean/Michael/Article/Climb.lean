module
public import Michael.Article.HitLimit

/-! # Iterating the local master extensions along arbitrary countable cuts -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

namespace Data
variable {d : Data S} {K : Set ι}

structure State (d : Data S) (K : Set ι) where
  J : Set ι
  sub : J ⊆ K
  proper : J ≠ K
  cut : d.Cut J
  q : Condition S
  good : d.Good J q
  W : Set (Condition S)
  req : W ∈ d.requests
  hit : Hit q J W

structure Moves (x y : State d K) (i : ι) (n : ℕ) : Prop where
  le : x.J ⊆ y.J
  covers : i ∈ y.J
  agrees : y.q.cut x.J = x.q
  sub : y.W ⊆ d.test n
  link : Next x.J x.W y.W

variable [WellFoundedLT ι]

theorem move_exists (sel : d.Selection) (hk : d.Cut K)
    (limit : ∀ i ∈ K, ∃ j ∈ K, i < j) (ih : ∀ j ∈ K, d.Lift (d.pre j))
    (x : State d K) (i : K) (n : ℕ) : ∃ y, Moves x y i.val n := by
  obtain ⟨j,hj,ej⟩ := d.cut_eq_pre x.cut hk x.sub x.proper
  have hm : max j i.val ∈ K := by
    rcases le_total j i.val with h|h
    · rw [max_eq_right h]; exact i.property
    · rw [max_eq_left h]; exact hj
  obtain ⟨k,hk',hbig⟩ := limit _ hm
  have hjk := lt_of_le_of_lt (le_max_left _ _) hbig
  have hik := lt_of_le_of_lt (le_max_right _ _) hbig
  have hsub : x.J ⊆ d.pre k := by
    rw [ej]
    exact fun _ h => ⟨h.1,lt_trans h.2 hjk⟩
  obtain ⟨V,hV,hv,hlink,hit⟩ := sel j (hk.1 hj) x.q (ej ▸ x.good) x.W x.req (ej ▸ x.hit) n
  obtain ⟨q,hq,he,hqv⟩ := ih k hk' x.J hsub x.cut x.q x.good V hV (ej.symm ▸ hit)
  have hne : d.pre k ≠ K := fun e => (lt_irrefl k) (show k ∈ d.pre k from e.symm ▸ hk').2
  exact ⟨⟨d.pre k,fun l hl => hk.2 k hk' l hl.1 hl.2,hne,d.cut_pre _,q,hq,V,hV,hqv⟩,
    hsub,⟨hk.1 i.property,hik⟩,he,hv,ej.symm ▸ hlink⟩

theorem extend_limit (sel : d.Selection) (sep : Separative (Condition S)) (hk : d.Cut K)
    (limit : ∀ i ∈ K, ∃ j ∈ K, i < j) (ih : ∀ j ∈ K, d.Lift (d.pre j)) : d.Lift K := by
  intro J hJ hj q hq W hw hit
  by_cases he : J = K
  · subst J
    exact ⟨q,hq,Condition.cut_eq_self hq.1,hit⟩
  obtain ⟨i,hi,_⟩ := d.cut_eq_pre hj hk hJ he
  obtain ⟨f,hf⟩ := Set.Countable.exists_surjective (show K.Nonempty from ⟨i,hi⟩)
    (d.small.mono hk.1)
  let start : State d K := ⟨J,hJ,he,hj,q,hq,W,hw,hit⟩
  choose step prop using fun n (x : State d K) => move_exists sel hk limit ih x (f n) n
  let x : ℕ → State d K := Nat.rec start step
  have h (n : ℕ) : Moves (x n) (x (n+1)) (f n).val n := prop n _
  let A (n) := (x n).J
  let B (n) := (x n).W
  have ha : Monotone A := monotone_nat_of_le_succ fun n => (h n).le
  have hc : ∀ i ∈ K, ∃ n, i ∈ A n := by
    intro j hj'
    obtain ⟨n,hn⟩ := hf ⟨j,hj'⟩
    have hx := (h n).covers
    rw [hn] at hx
    exact ⟨n+1,hx⟩
  obtain ⟨t,supp,eq⟩ := join_conditions (d.small.mono hk.1) (fun n => (x n).q)
    (fun n => (x n).sub) ha (fun n => (x n).good.1) (fun n => (h n).agrees)
  have ht (n) : Hit t (A n) (B n) := by
    intro r hr
    exact (x n).hit r (hr.trans ((t.le_cut (A n)).trans_eq (eq n)))
  have hall := hit_limit sep t (fun n => (x n).cut) ha hc (fun n => (x n).req)
    ht (fun n => (h n).link)
  refine ⟨t,⟨supp,?_⟩,eq 0,hall 0⟩
  intro n r hr
  obtain ⟨v,hv,hc'⟩ := hall (n+1) r hr
  exact ⟨v,(h n).sub hv,hc'⟩

theorem climb (sel : d.Selection) (step : d.Successors) (sep : Separative (Condition S))
    (hk : d.Cut K) (ih : ∀ j ∈ K, d.Lift (d.pre j)) : d.Lift K := by
  by_cases h : ∀ i ∈ K, ∃ j ∈ K, i < j
  · exact extend_limit sel sep hk h ih
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  have e : K = d.post i := by
    apply Subset.antisymm
    · exact fun j hj => ⟨hk.1 hj,h j hj⟩
    intro j hj
    exact (show j ≤ i from hj.2).eq_or_lt.elim (fun e => e.symm ▸ hi) (hk.2 _ hi j hj.1)
  rw [e]
  exact d.extend_successor step i (hk.1 hi) (ih _ hi)

theorem lift_all (sel : d.Selection) (step : d.Successors) (sep : Separative (Condition S)) :
    d.Lift d.I := by
  have h (i : ι) : d.Lift (d.pre i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih => exact climb sel step sep (d.cut_pre i) (fun j hj => ih j hj.2)
  exact climb sel step sep ⟨Subset.rfl,fun _ _ _ hj _ => hj⟩ (fun i _ => h i)

end Data
end Michael.Article.Advance
end
