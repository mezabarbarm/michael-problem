module
public import Michael.Article.Advance

/-! # Meeting a coherent sequence of requests at a limit -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

namespace Data
variable {d : Data S} {J K : Set ι}

theorem relative_cut {p q : Condition S} (hj : d.Cut J) (hp : p.support ⊆ d.I) (h : p ≤ q) :
    p.cut J ≤ q.cut J := by
  intro i
  by_cases hi : i ∈ J
  · have eq : prior (p.cut J).coord i = prior p.coord i := by
      apply prefix_congr
      intro j hj'
      by_cases he : j ∈ d.I
      · exact Condition.cut_mem p (hj.2 i hi j he hj')
      exact (p.cut_out (fun hm => he (hj.1 hm))).trans
        (Condition.outside (mt (@hp j) he)).symm
    rw [eq,p.cut_mem hi,q.cut_mem hi]
    exact h i
  · rw [q.cut_out hi]
    exact S.top _ _ _

theorem shrink_cut (p : Condition S) (h : J ⊆ K) : p.cut K ≤ p.cut J := by
  have e := (p.cut K).le_cut J
  rwa [Condition.cut_cut _ h] at e

variable {W : ℕ → Set (Condition S)} {A : ℕ → Set ι}

theorem earlier (next : ∀ n, Next (A n) (W n) (W (n+1))) {m n : ℕ} (h : n ≤ m)
    {u : Condition S} (hu : u ∈ W m) : ∃ v ∈ W n, u ≤ v := by
  induction h generalizing u with
  | refl => exact ⟨u,hu,le_rfl⟩
  | @step m _ ih =>
    obtain ⟨w,hw,huw,_⟩ := (next m).parent u hu
    obtain ⟨v,hv,hv'⟩ := ih hw
    exact ⟨v,hv,huw.trans hv'⟩

theorem hit_limit (sep : Separative (Condition S)) (t : Condition S)
    (cuts : ∀ n, d.Cut (A n)) (mono : Monotone A)
    (cof : ∀ i ∈ K, ∃ n, i ∈ A n)
    (req : ∀ n, W n ∈ d.requests) (hit : ∀ n, Hit t (A n) (W n))
    (next : ∀ n, Next (A n) (W n) (W (n+1))) (n : ℕ) :
    Hit t K (W n) := by
  intro r hr
  obtain ⟨v,hv,s,hs,hsv⟩ := hit (n+1) r hr
  obtain ⟨w,hw,_,parent⟩ := (next n).parent v hv
  have bound (m : ℕ) (hm : n+1 ≤ m) : s ≤ w.cut (A m) := by
    by_contra hn
    obtain ⟨b,hb,hoff⟩ := sep _ _ hn
    obtain ⟨u,hu,c,hc,hcu⟩ := hit m b (hb.trans (hs.trans hr))
    obtain ⟨z,hz,huz⟩ := earlier next hm hu
    have hcz := hcu.trans (relative_cut (cuts m) (d.supp _ (req m) u hu) huz)
    have hzw : z ≤ w := parent z hz ⟨c,
      hcz.trans (shrink_cut _ (mono ((Nat.le_succ n).trans hm))),
      (hc.trans (hb.trans hsv)).trans (shrink_cut _ (mono (Nat.le_succ n)))⟩
    exact hoff ⟨c,hc,hcz.trans (relative_cut (cuts m) (d.supp _ (req _) z hz) hzw)⟩
  refine ⟨w,hw,s,hs,?_⟩
  intro i
  by_cases hi : i ∈ K
  · obtain ⟨m,hm⟩ := cof i hi
    have e := bound (max (n+1) m) (le_max_left _ _) i
    rw [w.cut_mem (mono (le_max_right (n+1) m) hm)] at e
    rw [w.cut_mem hi]
    exact e
  · rw [w.cut_out hi]
    exact S.top _ _ _

theorem join_conditions (hK : K.Countable) (q : ℕ → Condition S)
    (sub : ∀ n, A n ⊆ K) (mono : Monotone A) (supp : ∀ n, (q n).support ⊆ A n)
    (step : ∀ n, (q (n+1)).cut (A n) = q n) :
    ∃ t : Condition S, t.support ⊆ K ∧ ∀ n, t.cut (A n) = q n := by
  have same (m n : ℕ) (h : m ≤ n) : (q n).cut (A m) = q m := by
    induction h with
    | refl => exact Condition.cut_eq_self (supp m)
    | @step k h ih => rw [← Condition.cut_cut _ (mono h),step,ih]
  let f (i : ι) : S.C i := if h : ∃ n, i ∈ A n then q h.choose i else S.trivial i
  have hs : {i | f i ≠ S.trivial i} ⊆ K := by
    intro i hi
    by_contra hn
    exact hi (dite_eq_right fun h => hn (sub h.choose h.choose_spec))
  let t : Condition S := ⟨f,hK.mono hs⟩
  refine ⟨t,hs,?_⟩
  intro n
  apply Condition.ext
  intro i
  by_cases hi : i ∈ A n
  · rw [t.cut_mem hi]
    change f i = _
    have he : ∃ k, i ∈ A k := ⟨n,hi⟩
    unfold f
    rw [dite_eq_left he]
    let m := max he.choose n
    have es (k : ℕ) (hk : k ≤ m) (hm : i ∈ A k) : q k i = q m i := by
      rw [← same k m hk,(q m).cut_mem hm]
    exact (es _ (le_max_left _ _) he.choose_spec).trans (es n (le_max_right _ _) hi).symm
  · exact (t.cut_out hi).trans (Condition.outside (mt (@supp n i) hi)).symm

end Data
end Michael.Article.Advance
end
