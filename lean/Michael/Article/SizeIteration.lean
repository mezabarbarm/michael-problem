module
public import Michael.Iteration.CH
public import Michael.Iteration.GraphContinuity
public import Michael.Reflection

/-! # Proposition A.2 for a general labelled countable support iteration
Indices below the length of the iteration are represented by initial
segments of omega two, with trivial iterands outside the desired interval.
Properness of the iteration is the input from the countable support
iteration theorem cited at the start of Appendix A.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set Cardinal BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open Michael.Forcing Michael.Forcing.Completion Michael.Internal Michael.Iteration
open Michael.First (DigitName graph graphSpace)
open scoped Classical
noncomputable section

namespace Michael.Article.IterationFacts
variable {S : System Kappa} {R : Presentation S} {L : Type}

theorem stage_chain (cc : ChainCondition (Condition S) (Order.succ ℵ₁))
    {J : Set Kappa} (hJ : IsLowerSet J) : ChainCondition (Stage S J) (Order.succ ℵ₁) := by
  intro T hT
  let f : Stage S J → Condition S := Subtype.val
  have hu : (f '' T).Pairwise (fun p q => ¬ Compatible p q) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hn ⟨r,hr,hr'⟩
    exact hT hp hq (fun e => hn (congrArg f e)) ⟨r.project J,
      (Condition.project_le_iff hJ).mpr hr,(Condition.project_le_iff hJ).mpr hr'⟩
  have he : #(f '' T) = #T := mk_image_eq (show Function.Injective f from Subtype.val_injective)
  rw [← he]
  exact cc _ hu

def EarlierReals (S : System Kappa) : Prop :=
  (∀ δ : Kappa, CountableBoundsBelow δ →
    ∀ z : BVSet.{0,0} (Completion (Stage S (Iio δ))),
    (z ∈ᴮ graphSpace (Completion (Stage S (Iio δ)))) =
      ⨆ β : Iio δ, (z ∈ᴮ translate
        (restriction S (IsLowerSet.Iio β.val) (Iio_subset_Iio β.property.le)).embedding
        (graphSpace (Completion (Stage S (Iio β.val)))))) ∧
  (∀ z : BVSet.{0,0} (Completion (Condition S)),
    (z ∈ᴮ graphSpace (Completion (Condition S))) =
      ⨆ β : Kappa, (z ∈ᴮ translate (projection S (IsLowerSet.Iio β)).embedding
        (graphSpace (Completion (Stage S (Iio β))))))

def BaireCover (P : Type) [Preorder P] (I : Type) : Prop :=
  ∃ f : I → DigitName (Completion P), (graphSpace (Completion P) =ᴮ
    BVSet.mk I (fun t => graph (f t).val) (fun _ => ⊤)) = ⊤

theorem proposition_A_2 (A : Labels R L) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : Separative (Condition S)) (hp : Proper (Condition S)) :
    (∀ β : Kappa,
      sentenceTruth.{0,0} (𝔹 := Completion (Stage S (Iio β))) continuumHypothesisF = ⊤ ∧
      BaireCover (Stage S (Iio β)) OmegaOne ∧
      ChainCondition (Stage S (Iio β)) (Order.succ ℵ₁)) ∧
    ChainCondition (Condition S) (Order.succ ℵ₁) ∧
    BaireCover (Condition S) Kappa ∧ EarlierReals S := by
  have cc := A.chain_condition ch hL hs hp
  refine ⟨?_,cc,A.final_graph_cover ch hL hs hp,fun _ h => stage_graph_continuity h hp,
    final_graph_continuity countableBounds_kappa hp⟩
  intro β
  obtain ⟨f,hf⟩ := A.omegaOne_cover ch hL hs hp β
  exact ⟨A.stage_CH ch hL hs hp β,⟨f,cover_eq_graphSpace f hf⟩,
    stage_chain cc (IsLowerSet.Iio β)⟩

end Michael.Article.IterationFacts
end
