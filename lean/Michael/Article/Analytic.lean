module

public import Michael.Article.Splitting

/-! # Analyticity of the parameters with unbounded section
This proves the first assertion of Lemma 2.1 on all of Baire space.
No restriction on the second coordinate (such as monotonicity) is needed.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Set List Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace Michael.Article.Splitting

variable {X : Type*} [TopologicalSpace X]

theorem all_closed {I : Sort*} {p : X → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext; simp]
  exact isClosed_iInter h

theorem and_closed {p q : X → Prop} (h : IsClosed {x | p x}) (g : IsClosed {x | q x}) :
    IsClosed {x | p x ∧ q x} := h.inter g

theorem split_closed {f : B → B} (hf : Continuous f)
    {a : X → Locations} {b : X → Heights} (ha : Continuous a) (hb : Continuous b) :
    IsClosed {x | Split f (a x) (b x)} := by
  unfold Split
  apply all_closed
  intro s
  apply and_closed
  · exact (isClosed_discrete (Ici s.length)).preimage ((continuous_apply s).comp hb)
  apply all_closed
  intro j
  apply and_closed
  · apply all_closed
    intro i
    apply all_closed
    intro _
    exact isClosed_eq ((continuous_apply i).comp ((continuous_apply (j :: s)).comp ha))
      ((continuous_apply i).comp ((continuous_apply s).comp ha))
  apply all_closed
  intro t
  apply all_closed
  intro _
  have eq : {x | j < f (a x t) (b x s)} =
      {x | ∀ i, b x s ≠ i ∨ j < f (a x t) i} := by
    ext x
    exact ⟨fun h i => or_iff_not_imp_left.mpr (fun he => (not_not.mp he) ▸ h),
      fun h => (h _).resolve_left (not_not.mpr rfl)⟩
  rw [eq]
  apply all_closed
  intro i
  exact ((isClosed_discrete {n : ℕ | n ≠ i}).preimage ((continuous_apply s).comp hb)).union
    ((isClosed_discrete (Ioi j)).preimage
      ((continuous_apply i).comp (hf.comp ((continuous_apply t).comp ha))))

def sections (A : Set (X × B)) (p : X) : Set B := {z | (p,z) ∈ A}

theorem splits_section [T2Space X] {F : B → X × B} (hf : Continuous F) (p : X) :
    ¬ BddStar (sections (range F) p) ↔
    ∃ x k, Split (fun z => (F z).2) x k ∧ ∀ s, (F (x s)).1 = p := by
  let S := {z | (F z).1 = p}
  have eq : sections (range F) p = (fun z => (F z).2) '' S := by
    ext y
    exact ⟨fun ⟨z,hz⟩ => ⟨z,congrArg Prod.fst hz,congrArg Prod.snd hz⟩,
      fun ⟨z,hz,h⟩ => ⟨z,Prod.ext hz h⟩⟩
  rw [eq]
  constructor
  · intro h
    obtain ⟨x,k,hx,hk,_⟩ := split_exists h (Y := fun _ => Unit) (fun _ _ => ())
    exact ⟨x,k,hx,hk⟩
  · rintro ⟨x,k,hx,hk⟩ ⟨g,hg⟩
    have ht : Rich univ := ⟨trivial,fun _ _ j => ⟨j,le_rfl,trivial⟩⟩
    obtain ⟨y,hy,hn,_⟩ := branch ht hf.snd hx g
    have hS : IsClosed S := isClosed_eq hf.fst continuous_const
    have hs : x '' univ ⊆ S := by rintro _ ⟨s,_,rfl⟩; exact hk s
    exact hn (hg _ (mem_image_of_mem _ (closure_minimal hs hS hy)))

theorem parametrize {A : Set X} (h : AnalyticSet A) :
    A = ∅ ∨ ∃ f : B → X, Continuous f ∧ range f = A := by
  obtain ⟨Z,t,pol,F,hF,rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp h
  cases isEmpty_or_nonempty Z
  · exact Or.inl (range_eq_empty _)
  obtain ⟨g,hg,onto⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
  exact Or.inr ⟨F ∘ g,hF.comp hg,onto.range_comp F⟩

theorem lemma_2_1_parameters [PolishSpace X] {A : Set (X × B)} (h : AnalyticSet A) :
    AnalyticSet {p | ¬ BddStar (sections A p)} := by
  rcases parametrize h with rfl | ⟨F,hF,rfl⟩
  · have hem (p : X) : BddStar (sections ∅ p) := ⟨id,fun _ h => h.elim⟩
    simpa [hem] using (analyticSet_empty (α := X))
  let T : Set (X × Locations × Heights) := {w |
    Split (fun u => (F u).2) w.2.1 w.2.2 ∧ ∀ s, (F (w.2.1 s)).1 = w.1}
  have hT : IsClosed T := by
    apply and_closed
    · exact split_closed hF.snd continuous_snd.fst continuous_snd.snd
    apply all_closed
    intro s
    exact isClosed_eq (hF.fst.comp ((continuous_apply s).comp continuous_snd.fst)) continuous_fst
  have eq : {p | ¬ BddStar (sections (range F) p)} = Prod.fst '' T := by
    ext p
    rw [Set.mem_ofPred_eq,splits_section hF p]
    exact ⟨fun ⟨x,k,h⟩ => ⟨(p,x,k),h,rfl⟩,fun ⟨w,h,he⟩ => he ▸ ⟨w.2.1,w.2.2,h⟩⟩
  rw [eq]
  let : PolishSpace B := by infer_instance
  let : PolishSpace Locations := by infer_instance
  let : PolishSpace Heights := by infer_instance
  let : PolishSpace (Locations × Heights) := by infer_instance
  exact hT.analyticSet.image_of_continuous continuous_fst

end Michael.Article.Splitting
end
