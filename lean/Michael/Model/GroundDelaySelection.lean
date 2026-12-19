module

public import Michael.Model.GroundDelay
public import Michael.Forcing.GroundStageMaps

/-! # Internal choice and reflected bounds for rank delays -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {R B w κ A S K : M}

theorem ground_delay_selection (hB : baireSpace B w)
    (hA : ∀ a, belongs a A → groundDelay R B w κ a) :
    ∃ I Q, functionGraph I A κ ∧ functionGraph Q A B ∧
      ∀ a i q, graphAt I a i → graphAt Q a q →
        groundBairePlus w q ∧ groundRankWindow R B w a q i := by
  let φ : Code 6 := belongsF 5 3 ⊓ exQ
    (groundBairePlusF 2 6 ⊓ groundRankWindowF 0 1 2 4 6 5)
  have eq (a i : M) : φ.Realize default (Fin.snoc (Fin.snoc ![R,B,w,κ] a) i) ↔
      belongs i κ ∧ ∃ q, groundBairePlus w q ∧ groundRankWindow R B w a q i := by
    simp only [φ,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      realize_belongs,realize_groundBairePlus,realize_groundRankWindow]
    rfl
  obtain ⟨I,hI,hi⟩ := ground_uniformize A φ ![R,B,w,κ] (by
    intro a ha
    exact (hA a ha).imp (fun i hi => (eq a i).mpr hi))
  simp only [eq] at hi
  have hIκ := hI.bounded_by (fun a i hai => (hi a i hai).1)
  let ψ : Code 6 := groundBairePlusF 2 5 ⊓ exQ
    (graphAtF 3 4 6 ⊓ groundRankWindowF 0 1 2 4 5 6)
  have eq' (a q : M) : ψ.Realize default (Fin.snoc (Fin.snoc ![R,B,w,I] a) q) ↔
      groundBairePlus w q ∧ ∃ i, graphAt I a i ∧ groundRankWindow R B w a q i := by
    simp only [ψ,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      realize_graphAt,realize_groundBairePlus,realize_groundRankWindow]
    rfl
  obtain ⟨Q,hQ,hq⟩ := ground_uniformize A ψ ![R,B,w,I] (by
    intro a ha
    obtain ⟨i,hai,_⟩ := hI.entry ha
    obtain ⟨q,hq,hw⟩ := (hi a i hai).2
    exact ⟨q,(eq' a q).mpr ⟨hq,i,hai,hw⟩⟩)
  simp only [eq'] at hq
  refine ⟨I,Q,hIκ,hQ.bounded_by (fun a q haq => (hB q).mpr (hq a q haq).1.1),?_⟩
  intro a i q hai haq
  obtain ⟨hp,i',hai',hwin⟩ := hq a q haq
  obtain rfl := hI.single hai hai'
  exact ⟨hp,hwin⟩

theorem groundSmallStages.delay_bounds (hS : groundSmallStages S B K κ)
    (hs : groundStageCover S B κ) (hm : groundIncreasingStages S)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K) (hB : baireSpace B w)
    (hA : ∀ a, belongs a A → groundDelay R B w κ a) :
    ∃ F, functionGraph F κ κ ∧ ∀ δ, belongs δ κ → groundClosedFunction F δ →
      groundStageContinuousAt S δ → ∀ E, graphAt S δ E →
        ∀ a, belongs a E → belongs a A → ∃ i, belongs i δ ∧
          ∃ q, belongs q E ∧ groundBairePlus w q ∧ groundRankWindow R B w a q i := by
  obtain ⟨I,Q,hI,hQ,hwin⟩ := ground_delay_selection hB hA
  obtain ⟨F₁,hF₁,hord⟩ := hS.ordinal_bounds hκ hk hI
  obtain ⟨F₂,hF₂,hmap⟩ := hS.map_bounds hs hm hκ hk hQ
  obtain ⟨F,hF,hmajor⟩ := hF₁.pair_majorant hF₂ hκ hk
  refine ⟨F,hF,?_⟩
  intro δ hδ hc hcont E hE a ha haA
  have hc₁ : groundClosedFunction F₁ δ := hc.of_majorant hF
    (hκ.cardinal.1.1 δ hδ) (hκ.cardinal.1.member hδ).1
    (fun i j hij => (hmajor i j hij).1)
  have hc₂ : groundClosedFunction F₂ δ := hc.of_majorant hF
    (hκ.cardinal.1.1 δ hδ) (hκ.cardinal.1.member hδ).1
    (fun i j hij => (hmajor i j hij).2)
  obtain ⟨i,_,hai,_⟩ := hI.2 a haA
  obtain ⟨q,_,haq,_⟩ := hQ.2 a haA
  exact ⟨i,groundStageOrdinalBound.reflected hF₁ hord hκ.cardinal.1 hδ hc₁ hcont hE
      a i ha haA hai,
    q,groundStageMaps.reflected hF₂ hmap hS.1 hm hκ.cardinal.1 hδ hc₂ hcont hE
      a q ha haA haq,
    hwin a i q hai haq⟩

end Michael.Internal
