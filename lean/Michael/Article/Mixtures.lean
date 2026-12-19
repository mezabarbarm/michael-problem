module
public import Michael.Article.FunctionNames

/-! # Extending the table calculation to arbitrary mixtures of inputs -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Cardinal Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open Michael.First (DigitName)
open scoped Classical
noncomputable section
namespace Michael.Article.IterationFacts
variable {S : System.{0,0} Kappa}

variable {δ : Kappa} {C : Type} [CompleteBooleanAlgebra C]

theorem refine_join {T : Type} (v : T → C) (h : (⨆ t, v t) = ⊤)
    (p : C) (hp : p ≠ ⊥) : ∃ b ≠ ⊥, b ≤ p ∧ ∃ t, b ≤ v t := by
  by_contra hh
  apply hp
  apply bot_unique
  rw [← inf_top_eq p,← h,inf_iSup_eq]
  apply iSup_le
  intro t
  exact (not_not.mp fun hn => hh ⟨_,hn,inf_le_left,t,inf_le_right⟩).le

theorem same_const {T : Type} {x : OutputName T C} {b : C} {i : T} {z : DigitName C}
    (hi : b ≤ x.ord i) (hz : b ≤ agreeDigits x.real z) : Same b x (constPair i z) := by
  constructor
  · intro j
    change b ⊓ x.ord j = b ⊓ (if i = j then ⊤ else ⊥)
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl,inf_top_eq,inf_eq_left.mpr hi]
    rw [ite_eq_right he,inf_bot_eq]
    exact bot_unique ((inf_le_inf hi le_rfl).trans_eq (x.total.2 i j he))
  · intro k n
    have e : agreeDigits x.real z = agreeDigits z x.real :=
      iInf_congr fun _ => iSup_congr fun _ => inf_comm _ _
    exact le_antisymm (le_inf inf_le_left ((inf_le_inf hz le_rfl).trans (agreeDigits_left _ _ k n)))
      (le_inf inf_le_left ((inf_le_inf (hz.trans_eq e) le_rfl).trans (agreeDigits_left _ _ k n)))

theorem read_list (f : Catalogue S)
    (cover : ∀ x : DigitName (At S δ), (⨆ k, agreeDigits x (liftCode f δ k)) = ⊤)
    (l : List (Before S δ)) (p : At S δ) (hp : p ≠ ⊥) :
    ∃ b ≠ ⊥, b ≤ p ∧ ∃ t : List (Iio δ × OmegaOne),
      List.Forall₂ (Same (emb S δ b)) (l.map (extendName δ))
        (decodeArgs f (t.map fun a => (a.1.val,a.2))) := by
  induction l generalizing p with
  | nil => exact ⟨p,hp,le_rfl,[],.nil⟩
  | cons x l ih =>
    obtain ⟨q,hq,hp',i,hi⟩ := refine_join x.ord x.total.1 p hp
    obtain ⟨r,hr,hq',k,hk⟩ := refine_join _ (cover x.real) q hq
    obtain ⟨b,hb,hr',t,ht⟩ := ih _ hr
    refine ⟨b,hb,hr'.trans (hq'.trans hp'),(i,k.2)::k::t,?_⟩
    rw [List.map_cons,List.map_cons,List.map_cons,decodeArgs]
    apply List.Forall₂.cons _ ht
    apply same_const
    · exact (OrderHomClass.mono (emb S δ) (hr'.trans (hq'.trans hi))).trans_eq (extend_inside _ _ _).symm
    · have e := OrderHomClass.mono (emb S δ) (hr'.trans hk)
      rw [map_agreeDigits,liftCode_eq] at e
      exact e

theorem glue {x : Final S}
    (h : ∀ p : At S δ, p ≠ ⊥ → ∃ b ≠ ⊥, b ≤ p ∧
      ∃ y : Before S δ, Same (emb S δ b) x (extendName δ y)) :
    ∃ y : Before S δ, extendName δ y = x := by
  let W := {b : At S δ | ∃ y : Before S δ, Same (emb S δ b) x (extendName δ y)}
  have tot : (⨆ b : W, b.val) = ⊤ := by
    by_contra hn
    obtain ⟨b,hb,hb',hy⟩ := h (⨆ b : W, b.val)ᶜ (fun e => hn (compl_eq_bot.mp e))
    have hl : b ≤ ⨆ b : W, b.val := le_iSup (fun t : W => t.val) ⟨b,hy⟩
    exact hb (bot_unique ((le_inf hl hb').trans_eq inf_compl_eq_bot))
  have parts (u : Algebra S) : u = ⨆ b : W, emb S δ b.val ⊓ u := by
    rw [← iSup_inf_eq,← map_iSup,tot,map_top,top_inf_eq]
  have all (b : W) : ∃ y : Before S δ, Same (emb S δ b.val) x (extendName δ y) := b.property
  choose y hy using all
  have ready : Ready δ x := by
    constructor
    · intro i hi
      have hi' : i < δ := by
        by_contra hn
        apply hi
        rw [parts (x.ord i)]
        apply bot_unique
        refine iSup_le fun b => ?_
        rw [(hy b).1 i,extend_outside δ _ _ hn,inf_bot_eq]
      refine ⟨hi',⨆ b : W, b.val ⊓ (y b).ord ⟨i,hi'⟩,?_⟩
      rw [map_iSup]
      refine Eq.trans ?_ (parts (x.ord i)).symm
      apply iSup_congr
      intro b
      rw [map_inf,(hy b).1 i,extend_inside δ (y b) ⟨i,hi'⟩]
    · intro i n
      refine ⟨⨆ b : W, b.val ⊓ (y b).real.val i n,?_⟩
      rw [map_iSup]
      refine Eq.trans ?_ (parts (x.real.val i n)).symm
      refine iSup_congr fun b => ?_
      rw [map_inf,(hy b).2]
      rfl
  obtain ⟨z,hz⟩ := ready.descend le_rfl
  exact ⟨z,agrees_eq hz⟩

end Michael.Article.IterationFacts
end
