module
public import Michael.Article.Restriction
public import Michael.Article.Preservation

/-! # Proposition A.2 and Lemma 5.1 with the same local hypotheses
An iteration of shorter length is padded by trivial iterands.
The carrier at a coordinate is forced into a checked family indexed by
omega one, as in the coding convention of the appendix. Properness
uses the countable-hull criterion on individual coordinate names.
The size and reflection calculations do not require a Laver hypothesis.
-/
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
open Michael.Article.Advance

variable {R : Presentation S}

theorem proposition_A_2_local (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (proper : ProperIterands S) (sep : ∀ i, (R.iterand i).Separative)
    (g : Kappa → OmegaOne → PSet.{0})
    (small : ∀ i, subsetValue (R.iterand i).carrier (check (PSet.mk OmegaOne (g i))) = ⊤) :
    Proper (Condition S) ∧
    (∀ β : Kappa,
      sentenceTruth.{0,0} (𝔹 := Completion (Stage S (Iio β))) continuumHypothesisF = ⊤ ∧
      BaireCover (Stage S (Iio β)) OmegaOne ∧
      ChainCondition (Stage S (Iio β)) (Order.succ ℵ₁)) ∧
    ChainCondition (Condition S) (Order.succ ℵ₁) ∧
    BaireCover (Condition S) Kappa ∧ EarlierReals S := by
  have hs := R.separative sep
  have hp := proper_iteration proper hs
  exact ⟨hp,proposition_A_2 (Labels.of_checked g small) ch mk_omegaOne.le hs hp⟩

theorem lemma_5_1_local (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (proper : ProperIterands S) (sep : ∀ i, (R.iterand i).Separative)
    (g : Kappa → OmegaOne → PSet.{0})
    (small : ∀ i, subsetValue (R.iterand i).carrier (check (PSet.mk OmegaOne (g i))) = ⊤)
    (H : ℕ → List (Final S) → Final S) (hH : Local H) :
    ∃ C : Set Kappa, IsClub C ∧ ∀ δ ∈ C, Order.cof (Iio δ) = ℵ₁ →
      ∃ F : ℕ → List (Before S δ) → Before S δ, Local F ∧
        ∀ n l, extendName δ (F n l) = H n (l.map (extendName δ)) :=
  lemma_5_1_functions (Labels.of_checked g small) ch mk_omegaOne.le sep
    (proper_iteration proper (R.separative sep)) H hH

end Michael.Article.IterationFacts
end
