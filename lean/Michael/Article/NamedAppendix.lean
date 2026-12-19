module
public import Michael.Article.NamedPreservation

/-! # The appendix and reflection from hypotheses on individual iterands -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Cardinal Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open Michael.First (DigitName)
open scoped Classical
noncomputable section
namespace Michael.Article.IterationFacts
variable {S : System.{0,0} Kappa}

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory Michael.Internal

variable {R : Presentation S}

theorem proposition_A_2_named (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (proper : ∀ i, Named.ProperName (R.iterand i)) (sep : ∀ i, (R.iterand i).Separative)
    (g : Kappa → OmegaOne → PSet.{0})
    (small : ∀ i, subsetValue (R.iterand i).carrier (check (PSet.mk OmegaOne (g i))) = ⊤) :
    Proper (Condition S) ∧
    (∀ β : Kappa,
      sentenceTruth.{0,0} (𝔹 := Completion (Stage S (Iio β))) continuumHypothesisF = ⊤ ∧
      BaireCover (Stage S (Iio β)) OmegaOne ∧
      ChainCondition (Stage S (Iio β)) (Order.succ ℵ₁)) ∧
    ChainCondition (Condition S) (Order.succ ℵ₁) ∧
    BaireCover (Condition S) Kappa ∧ EarlierReals S :=
  proposition_A_2_local ch (Named.collect proper) sep g small

theorem lemma_5_1_named (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (proper : ∀ i, Named.ProperName (R.iterand i)) (sep : ∀ i, (R.iterand i).Separative)
    (g : Kappa → OmegaOne → PSet.{0})
    (small : ∀ i, subsetValue (R.iterand i).carrier (check (PSet.mk OmegaOne (g i))) = ⊤)
    (H : ℕ → List (Final S) → Final S) (hH : Local H) :
    ∃ C : Set Kappa, IsClub C ∧ ∀ δ ∈ C, Order.cof (Iio δ) = ℵ₁ →
      ∃ F : ℕ → List (Before S δ) → Before S δ, Local F ∧
        ∀ n l, extendName δ (F n l) = H n (l.map (extendName δ)) :=
  lemma_5_1_local ch (Named.collect proper) sep g small H hH

end Michael.Article.IterationFacts
end
