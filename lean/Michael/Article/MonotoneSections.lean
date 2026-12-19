module
public import Michael.Article.SelectionAnalytic

/-! # The two clauses of Lemma 2.1 on the subspace of monotone reals -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter Topology MeasureTheory
open scoped Classical
namespace Michael.Article.Splitting

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]
  {Y : ℕ → Type*} [∀ i, Finite (Y i)] [∀ i, TopologicalSpace (Y i)] [∀ i, DiscreteTopology (Y i)]

theorem parameters_Mon {A : Set (X × ↥Mon)} (ha : AnalyticSet A) :
    AnalyticSet {p : X | ¬ BddStar (Subtype.val '' {x : ↥Mon | (p,x) ∈ A})} := by
  let f (w : X × ↥Mon) : X × B := (w.1,w.2.val)
  have hf : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h (p : X) : Subtype.val '' {x : ↥Mon | (p,x) ∈ A} = sections (f '' A) p := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨(p,u),hu,rfl⟩
    · rintro ⟨⟨q,u⟩,h,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (q,u.val) = (p,x) from e)
      exact ⟨u,h,rfl⟩
  simp only [h]
  exact lemma_2_1_parameters (ha.image_of_continuous hf)

theorem selection_Mon {J : Set (↥Mon × (∀ i, Y i))} (hj : AnalyticSet J)
    (hu : ¬ BddStar (Subtype.val '' (Prod.fst '' J))) (w : B) (hw : ∀ i, 0 < w i)
    (ht : Tendsto w atTop atTop) :
    ∃ S : ∀ i, Set (Y i), (∀ i, (S i).ncard ≤ w i) ∧
      ¬ BddStar (Subtype.val '' (restrictColors J S)) := by
  let f (z : ↥Mon × (∀ i, Y i)) : B × (∀ i, Y i) := (z.1.val,z.2)
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hu' : ¬ BddStar (Prod.fst '' (f '' J)) := by
    intro h
    apply hu
    apply h.mono
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨f z,mem_image_of_mem f hz,rfl⟩
  obtain ⟨S,hs,h⟩ := lemma_2_1_selection (hj.image_of_continuous hf) hu' w hw ht
  refine ⟨S,hs,fun e => h (e.mono ?_)⟩
  rintro x ⟨y,⟨⟨u,v⟩,hz,he⟩,hv⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u.val,v) = (x,y) from he)
  exact ⟨u,⟨v,hz,hv⟩,rfl⟩

end Michael.Article.Splitting
