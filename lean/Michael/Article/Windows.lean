module
public import Michael.Article.Rank

/-! # The interval inequality of Lemma 5.2 and the final contradiction
This proof uses both stationary sets of the printed argument. The earlier
internal proof of the consistency result uses the lottery iteration.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2700000
open Set Cardinal
open scoped Classical
noncomputable section
namespace Michael.Article.Ranks

variable {s : Stages} {r : B → Kappa}

def Window (x a q : B) := ∃ N, ∀ n ≥ N, ∃ k ∈ Icc n (q n), a k < x k

theorem window_iff (x a q : B) : Window x a q ↔ ¬ G x a q := by
  constructor
  · rintro ⟨N,h⟩ g
    obtain ⟨n,hn,h'⟩ := g N
    obtain ⟨k,hk,he⟩ := h n hn
    exact he.not_ge (h' k hk.1 hk.2)
  · intro h
    by_contra hn
    apply h
    intro N
    by_contra hi
    apply hn
    refine ⟨N,?_⟩
    intro n hn
    by_contra he
    exact hi ⟨n,hn,fun k h1 h2 => le_of_not_gt (fun hh => he ⟨k,⟨h1,h2⟩,hh⟩)⟩

theorem lemma_5_2_windows (hr : Rank r) (freq : Frequent (FirstCut s)) (a : B) (ha : a ∈ MonPlus) :
    ∃ i : Kappa, ∃ q ∈ BPlus, ∀ x ∈ Mon, i ≤ r x →
      ∃ N, ∀ n ≥ N, ∃ k ∈ Icc n (q n), a k < x k := by
  by_contra hn
  have fail (q : B) (i : Kappa) : ∃ x : B, q ∈ BPlus → x ∈ Mon ∧ i ≤ r x ∧ G x a q := by
    by_cases hq : q ∈ BPlus
    · have h : ∃ x ∈ Mon, i ≤ r x ∧ G x a q := by
        by_contra h
        exact hn ⟨i,q,hq,fun x hx ht => (window_iff x a q).mpr (fun g => h ⟨x,hx,ht,g⟩)⟩
      obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    exact ⟨id,fun h => (hq h).elim⟩
  choose z hz using fail
  let H (q : B) (i : Kappa) : Output := (r q,z q i,a)
  obtain ⟨C,hC,hh⟩ := s.reflection H
  obtain ⟨δ,hδ,hd⟩ := freq hC
  obtain ⟨maps,old⟩ := hh δ hd hδ.1
  have hc := countableBoundsBelow_of_cof hδ.1
  obtain ⟨j,hj⟩ := hc.nonempty
  have ha' : a ∈ s.V δ := (maps _ (s.inhabited δ) j hj).2.2
  obtain ⟨T,hT,down,hit⟩ := hδ.2 a ha' ha
  apply compact_obstruction hr hc hT
  · intro i hi
    have gaps : OldGaps (s.V δ) (upperPart (restrictTable (s.V δ) δ H) i) a := by
      intro q hq hplus
      obtain ⟨hm,hb,hg⟩ := hz q i hplus
      have hv : z q i ∈ s.V δ := (maps q hq i hi).2.1
      exact ⟨z q i,⟨hm,j,H (z q i) j,⟨hv,hj,rfl⟩,hb⟩,hg⟩
    obtain ⟨x,⟨_,k,v,⟨_,_,he⟩,hrx⟩,y,hy,hxy⟩ := hit _ old i hi gaps
    change H x k = v at he
    subst v
    exact ⟨y,hy,hrx.trans (hr.mono hxy)⟩
  · intro y hy
    obtain ⟨f,hf,h⟩ := down y hy
    exact (hr.mono h).trans_lt (maps f hf j hj).1

theorem no_rank (h₀ : Frequent (FirstCut s)) (h₁ : Frequent (SecondCut s)) (hr : Rank r) : False := by
  have win (a : B) : ∃ i : Kappa, ∃ q : B, a ∈ MonPlus → q ∈ BPlus ∧
      ∀ x ∈ Mon, i ≤ r x → Window x a q := by
    by_cases ha : a ∈ MonPlus
    · obtain ⟨i,q,hq,h⟩ := lemma_5_2_windows hr h₀ a ha
      exact ⟨i,q,fun _ => ⟨hq,h⟩⟩
    exact ⟨r id,id,fun h => (ha h).elim⟩
  choose i q hw using win
  choose x hx using hr.cofinal
  let H (a : B) (j : Kappa) : Output := (i a,q a,runningMax (x j))
  obtain ⟨C,hC,hh⟩ := s.reflection H
  obtain ⟨δ,hδ,hd⟩ := h₁ hC
  obtain ⟨maps,_⟩ := hh δ hd hδ.1
  have hc := countableBoundsBelow_of_cof hδ.1
  obtain ⟨K,hK,hm,dom,gaps⟩ := hδ.2
  apply compact_obstruction hr hc hK
  · intro j hj
    obtain ⟨y,hy,he⟩ := dom _ (maps _ (s.inhabited δ) j hj).2.2
    exact ⟨y,hy,(hx j).trans (hr.mono ((LeStar.of_le (le_runningMax (x j))).trans he))⟩
  · intro y hy
    obtain ⟨a,ha,hma,g⟩ := gaps y hy
    obtain ⟨j,hj⟩ := hc.nonempty
    obtain ⟨hle,hq,_⟩ := maps a ha j hj
    have hlt : r y < i a := lt_of_not_ge fun e =>
      (window_iff y a (q a)).mp ((hw a hma).2 y (hm hy) e) (g (q a) hq (hw a hma).1)
    exact hlt.trans hle

end Michael.Article.Ranks
end
