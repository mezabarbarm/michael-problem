module
public import Michael.Article.Analytic
public import Michael.Article.Thinning

/-! # Lemma 2.1, the selection assertion -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter Topology MeasureTheory
open scoped Classical
namespace Michael.Article.Splitting
variable {Y : ℕ → Type*} [∀ i, Finite (Y i)] [∀ i, TopologicalSpace (Y i)]
  [∀ i, DiscreteTopology (Y i)]

def restrictColors {X : Type*} (J : Set (X × (∀ i, Y i))) (S : ∀ i, Set (Y i)) : Set X :=
  {x | ∃ v, (x,v) ∈ J ∧ ∀ i, v i ∈ S i}

theorem lemma_2_1_selection {J : Set (B × (∀ i, Y i))} (hj : AnalyticSet J)
    (hu : ¬ BddStar (Prod.fst '' J)) (w : B) (hw : ∀ i, 0 < w i)
    (ht : Tendsto w atTop atTop) :
    ∃ S : ∀ i, Set (Y i), (∀ i, (S i).ncard ≤ w i) ∧ ¬ BddStar (restrictColors J S) := by
  rcases parametrize hj with rfl | ⟨F,hF,rfl⟩
  · exact (hu ⟨id,fun _ ⟨_,h,_⟩ => h.elim⟩).elim
  let f (z : B) := (F z).1
  let c (z : B) := (F z).2
  have big : ¬ BddStar (f '' univ) := by
    intro h
    apply hu
    apply h.mono
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,trivial,rfl⟩
  obtain ⟨x,k,h,_,hc⟩ := split_exists big c
  obtain ⟨T,hT,S,hS,hs⟩ := sparse hc w hw ht
  refine ⟨S,hS,?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨z,_,hn,hz⟩ := branch hT hF.fst h g
  apply hn
  apply hg
  refine ⟨c z,mem_range_self z,?_⟩
  intro i
  have hi : IsClosed {u | c u i ∈ S i} :=
    (isClosed_discrete _).preimage ((continuous_apply i).comp hF.snd)
  apply closure_minimal _ hi (hz i)
  rintro _ ⟨s,j,hij,hj,rfl⟩
  exact hs _ _ hj _ hij

end Michael.Article.Splitting
