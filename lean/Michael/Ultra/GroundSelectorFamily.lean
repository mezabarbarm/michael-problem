module

public import Michael.Ultra.GroundInvariantRecursion

/-! # Meeting the internal selector tasks along the first uncountable ordinal -/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {w Ω X W K E H i A : M}

def groundSelectorGoal (w E i A : M) : Prop :=
  ∀ S, graphAt E S i → groundSinglePick S →
    ∃ f r, groundMonPlus w f ∧ pairCode r S f ∧ belongs r A

def groundSelectorGoalF : Code 4 :=
  allQ (impQ (graphAtF 1 4 2) (impQ (groundSinglePickF 4)
    (exQ (exQ (groundMonPlusF 0 5 ⊓ (pairCodeF 6 4 5 ⊓ belongsF 6 3))))))

theorem realize_groundSelectorGoal (w E i A : M) :
    groundUltraGoal groundSelectorGoalF ![w,E] i A ↔ groundSelectorGoal w E i A := by
  simp only [groundUltraGoal,groundSelectorGoalF,groundSelectorGoal,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_groundSinglePick,
    realize_groundMonPlus,realize_pairCode,realize_belongs]
  rfl

variable [M ⊨ ZFC.theory]

theorem ground_selector_step {D : M} (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (he : injectiveGraph E X K) (hh : ∀ S, belongs S X → ∀ f r, groundMonPlus w f →
      pairCode r S f → belongs r H)
    (ha : groundUltraGood Ω w H D A) (hc : embeds A w) (i : M) :
    ∃ B, isSubset A B ∧ groundUltraGood Ω w H D B ∧ embeds B w ∧ groundSelectorGoal w E i B := by
  by_cases h : ∃ S, graphAt E S i ∧ groundSinglePick S
  · obtain ⟨S,hS,hs⟩ := h
    obtain ⟨B,f,r,hB,hf,hr,hc',hi⟩ := ha.2.2.add_selector hw hΩ hc hs
    have hir := hh S ((show functionOn E X from ⟨K,he.1⟩).domain hS) f r hf hr
    have hsub : isSubset A B := fun x hx => (hB x).mpr (.inl hx)
    refine ⟨B,hsub,⟨fun x hx => hsub x (ha.1 x hx),?_,hi⟩,hc',?_⟩
    · intro x hx
      rcases (hB x).mp hx with h|rfl
      · exact ha.2.1 x h
      · exact hir
    · intro T hT _
      obtain rfl := he.2 _ _ _ ⟨hS,hT⟩
      exact ⟨f,r,hf,hr,(hB r).mpr (.inr rfl)⟩
  exact ⟨A,fun _ => id,ha,hc,fun S hS hs => (h ⟨S,hS,hs⟩).elim⟩

theorem ground_selector_family (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (hK : groundHartogs w K) (hW : powerSet W w) (hk : embeds W K) :
    ∃ T X A, groundSequences T w w ∧ groundProduct X Ω T ∧ groundUltraInvariant Ω w A ∧
      ∀ S, isSubset S X → groundSinglePick S →
        ∃ f r, groundMonPlus w f ∧ pairCode r S f ∧ belongs r A := by
  obtain ⟨T,ht,_⟩ := ground_sequences w hw
  obtain ⟨X,hX,_⟩ := ground_product Ω T
  obtain ⟨V,hV,_⟩ := ground_product w w
  have hx := (hX.embeds hV (hΩ.countable hw) (ht.countable hw (embeds.refl w))).trans
    (embeds_pairs_omega hw (fun p hp => (hV p).mp hp))
  obtain ⟨Y,hy⟩ := ground_powerset X
  obtain ⟨E,he⟩ := (hx.powersets hy hW).trans hk
  obtain ⟨B,hB,_⟩ := ground_functions w w
  obtain ⟨H,hH⟩ := ground_pair_bound Y B
  obtain ⟨D,_,hd⟩ := hw.1.1
  have good : groundUltraGood Ω w H D D :=
    ⟨fun _ => id,fun x h => (hd x h).elim,.empty hw hΩ hd⟩
  obtain ⟨A,ha,_,hall⟩ := ground_ultra_recursion hw hΩ good
    (embeds.subset (fun x h => (hd x h).elim)) hK.cardinal.1 hK.small
    groundSelectorGoalF ![w,E] (by
      intro i _ C hC hc
      simp only [realize_groundSelectorGoal]
      exact ground_selector_step hw hΩ he
        (fun S hS f r hf => hH S hS f ((hB f).mpr hf.1) r) hC hc i)
  refine ⟨T,X,A,ht,hX,ha.2.2,fun S hs hsingle => ?_⟩
  obtain ⟨i,hi,hsi,_⟩ := he.1.2 S ((hy S).mpr hs)
  obtain ⟨C,hc,h⟩ := hall i hi
  obtain ⟨f,r,hf,hr,hc'⟩ := (realize_groundSelectorGoal w E i C).mp h S hsi hsingle
  exact ⟨f,r,hf,hr,hc r hc'⟩

end Michael.Internal
