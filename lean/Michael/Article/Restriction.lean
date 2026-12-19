module
public import Michael.Article.Mixtures

/-! # Lemma 5.1 in function form

A family H with arbitrary arities is restricted to a single family F
over the earlier Boolean algebra. We prove exact equality after
embedding and locality of F on every tuple of earlier names, including
names which do not choose a single catalogue index in the ground model.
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

theorem transfer_lists {δ : Kappa} {b : At S δ} {x y : List (Before S δ)}
    (h : List.Forall₂ (Same b) x y) :
    List.Forall₂ (Same (emb S δ b)) (x.map (extendName δ)) (y.map (extendName δ)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ((same_extend _ _ _).mpr h) ih

theorem lemma_5_1_functions {R : Presentation S} {L : Type}
    (A : Labels R L) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : ∀ i, (R.iterand i).Separative) (hp : Proper (Condition S))
    (H : ℕ → List (Final S) → Final S) (hH : Local H) :
    ∃ C : Set Kappa, IsClub C ∧ ∀ δ ∈ C, Order.cof (Iio δ) = ℵ₁ →
      ∃ F : ℕ → List (Before S δ) → Before S δ, Local F ∧
        ∀ n l, extendName δ (F n l) = H n (l.map (extendName δ)) := by
  obtain ⟨f,_,result⟩ := lemma_5_1 A ch hL (R.separative hs) hp
  obtain ⟨C,hC,h⟩ := result (fun k => H k.1 (decodeArgs f k.2))
  refine ⟨C,hC,?_⟩
  intro δ hd hδ
  obtain ⟨cover,T,hT⟩ := h δ hd hδ
  have individual (n) (l : List (Before S δ)) :
      ∃ z, extendName δ z = H n (l.map (extendName δ)) := by
    apply glue
    intro p hp
    obtain ⟨b,hb,hle,t,ht⟩ := read_list f cover l p hp
    refine ⟨b,hb,hle,T (n,t),?_⟩
    rw [agrees_eq (hT (n,t))]
    exact hH n _ _ _ ht
  choose F hF using individual
  refine ⟨F,?_,hF⟩
  intro n b x y he
  apply (same_extend _ _ _).mp
  rw [hF,hF]
  exact hH _ _ _ _ (transfer_lists he)

end Michael.Article.IterationFacts
end
