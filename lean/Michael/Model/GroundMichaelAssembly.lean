module

public import Michael.Model.GroundMichaelAssemblyGap

/-! # The last two uses of the compacta, in arbitrary internal ZFC models

The two cut hypotheses are explicit. They concern the actual final compacta
and the chosen components. In particular the first one is allowed to depend
on the rank: the restrictions needed for insertion must be read in the
prefix model, not just in the final model.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]

/-- At a cut chosen also for the given rank, the first compactum has slow
branches and inserts into every high section passing the gap tests. -/
def groundFirstCompactCuts (S B w κ : M) : Prop :=
  ∀ R, groundRankData R B w κ → ∀ a, groundMonPlus w a →
    ∀ F, functionGraph F κ κ → ∃ δ E T,
      belongs δ κ ∧ groundCountableBounds w δ ∧ groundClosedFunction F δ ∧
      groundStageContinuousAt S δ ∧ graphAt S δ E ∧ belongs a E ∧
      isSubset T B ∧ baireCompact T B w ∧
      (∀ y, belongs y T → ∃ f, belongs f E ∧ groundEventuallyLE y f w) ∧
      ∀ i, belongs i δ →
        (∀ q, belongs q E → groundBairePlus w q →
          ∃ x, belongs x E ∧ groundGapHigh R w a i q x) →
        ∃ x, belongs x E ∧ ∃ y, belongs y T ∧ groundEventuallyLE x y w ∧
          ∃ α, graphAt R x α ∧ isSubset i α

/-- The star compactum over a continuous closed cut, including all branches
in the final model. The same compactum must meet both requirements. -/
def groundSecondCompactCuts (S B w κ : M) : Prop :=
  ∀ F, functionGraph F κ κ → ∃ δ E T,
    belongs δ κ ∧ groundCountableBounds w δ ∧ groundClosedFunction F δ ∧
    groundStageContinuousAt S δ ∧ graphAt S δ E ∧
    isSubset T B ∧ baireCompact T B w ∧
    (∀ y, belongs y T → groundUltraMono y) ∧
    (∀ y, belongs y T → ∃ a, belongs a E ∧ groundMonPlus w a ∧
      ∀ q, belongs q E → groundBairePlus w q → groundGap w y a q) ∧
    (∀ x, belongs x E → ∃ y, belongs y T ∧ groundEventuallyLE x y w)

variable [M ⊨ ZFC.theory] {R S B w K κ : M}

theorem groundFirstCompactCuts.delay (h₁ : groundFirstCompactCuts S B w κ)
    (hw : omegaSet w) (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hS : groundSmallStages S B K κ) (hs : groundStageCover S B κ)
    (hm : groundIncreasingStages S) (hR : groundRankData R B w κ)
    {a : M} (ha : groundMonPlus w a) : groundDelay R B w κ a := by
  by_contra hn
  obtain ⟨F₁,hF₁,hlow⟩ := hS.rank_bounds hR.1 hκ hk
  obtain ⟨F₂,hF₂,hstep⟩ := hS.gap_steps hs hm hκ hk hR.1 hn
  obtain ⟨F,hF,hmajor⟩ := hF₁.pair_majorant hF₂ hκ hk
  obtain ⟨δ,E,T,hδ,hcof,hc,hcont,hE,_,hTB,hT,hslow,hins⟩ := h₁ R hR a ha F hF
  have ho := hκ.cardinal.1
  have c₁ : groundClosedFunction F₁ δ := hc.of_majorant hF (ho.1 δ hδ)
    (ho.member hδ).1 (fun i j h => (hmajor i j h).1)
  have c₂ : groundClosedFunction F₂ δ := hc.of_majorant hF (ho.1 δ hδ)
    (ho.member hδ).1 (fun i j h => (hmajor i j h).2)
  exact hR.first_conflict hw ho (ho.member hδ) hcof (hS.2 δ E hE).1 hTB hT
    (groundStageRankBound.reflected_below hF₁ hlow ho hδ c₁ hcont E hE) hslow
    (fun i hi => hins i hi (groundGapStep.reflected hF₂ hstep hS.1 hm ho hδ c₂ hcont hE i hi))

/-- Taking a constant closure function places the star above a prescribed
stage; the small family itself need not belong to that stage. -/
theorem groundSecondCompactCuts.bounded (h₂ : groundSecondCompactCuts S B w κ)
    (hw : omegaSet w) (hB : baireSpace B w) (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hS : groundSmallStages S B K κ) (hs : groundStageCover S B κ)
    (hm : groundIncreasingStages S) : groundSmallBounded B w K := by
  intro A hAB hAK
  obtain ⟨j,hj,hcap⟩ := hs.small_capture hS.1 hm hκ hk hAB hAK
  obtain ⟨F,hF,he⟩ := ground_definable_function κ κ (sameF 2 0) ![j]
    (fun _ x => x = j) (fun _ _ => by simp only [realize_same]; rfl)
    (fun _ _ => ⟨j,rfl,fun _ e => e⟩) (fun _ _ _ e => e.symm ▸ hj)
  obtain ⟨δ,E,T,hδ,hcof,hc,_,hE,hTB,hT,_,_,hdom⟩ := h₂ F hF
  obtain ⟨e,_,hempty⟩ := hw.1.1
  obtain ⟨i,hi,_⟩ := hcof e (fun x hx => (hempty x hx).elim)
    ((embeds.refl w).of_subset (fun x hx => (hempty x hx).elim))
  have hjδ := hc i j hi ((he i (hκ.cardinal.1.1 δ hδ i hi) j).mpr rfl)
  obtain ⟨D,hD,_⟩ := hS.1.entry hj
  obtain ⟨g,hg,hbound⟩ := hT.eventual_bound hw hB hTB
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hdom x (hm j δ D E hD hE
    ((hκ.cardinal.1.member hδ).1 j hjδ) x (hcap D hD x hx))
  exact groundEventuallyLE.trans hw ((hB y).mp (hTB y hy)) hxy (hbound y hy)

theorem groundSecondCompactCuts.no_rank (h₂ : groundSecondCompactCuts S B w κ)
    (hw : omegaSet w) (hB : baireSpace B w) (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hS : groundSmallStages S B K κ) (hs : groundStageCover S B κ)
    (hm : groundIncreasingStages S) (h₁ : groundFirstCompactCuts S B w κ) :
    ∀ R, ¬groundRankData R B w κ := by
  intro R hR
  obtain ⟨A,hA⟩ := ground_separate B (groundMonPlusF 0 1) ![w]
  simp only [realize_groundMonPlus] at hA
  have hd : ∀ a, belongs a A → groundDelay R B w κ a :=
    fun a ha => h₁.delay hw hκ hk hS hs hm hR ((hA a).mp ha).2
  obtain ⟨F₁,hF₁,hd'⟩ := hS.delay_bounds hs hm hκ hk hB hd
  obtain ⟨F₂,hF₂,hhigh⟩ := hs.rank_stages hR.2.2.1
  obtain ⟨F,hF,hmajor⟩ := hF₁.pair_majorant hF₂ hκ hk
  obtain ⟨δ,E,T,hδ,hcof,hc,hcont,hE,hTB,hT,hmono,hslow,hdom⟩ := h₂ F hF
  have ho := hκ.cardinal.1
  have c₁ : groundClosedFunction F₁ δ := hc.of_majorant hF (ho.1 δ hδ)
    (ho.member hδ).1 (fun i j h => (hmajor i j h).1)
  have c₂ : groundClosedFunction F₂ δ := hc.of_majorant hF (ho.1 δ hδ)
    (ho.member hδ).1 (fun i j h => (hmajor i j h).2)
  have hEB := (hS.2 δ E hE).1
  refine hR.second_conflict hw ho (ho.member hδ) hcof hEB hTB hT hmono ?_ hslow ?_ hdom
  · intro a ha hap
    exact hd' δ hδ c₁ hcont E hE a ha ((hA a).mpr ⟨hEB a ha,hap⟩)
  · intro i hi
    obtain ⟨x,hx,α,hxα,hiα⟩ := groundStageHigh.reflected hF₂ hhigh hS.1 hm ho hδ c₂ hE i hi
    exact ⟨x,hx,α,hxα,(ho.member (hR.1.value (hEB x hx) hxα)).1 i hiα⟩

theorem groundRankPrinciple.of_compact_cuts (hw : omegaSet w) (hB : baireSpace B w)
    (hK : groundHartogs w K) (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hBκ : embeds B κ) (hS : groundSmallStages S B K κ) (hs : groundStageCover S B κ)
    (hm : groundIncreasingStages S) (h₁ : groundFirstCompactCuts S B w κ)
    (h₂ : groundSecondCompactCuts S B w κ) : groundRankPrinciple M :=
  ⟨w,B,K,κ,hw,hB,hK,hκ,hBκ,h₂.bounded hw hB hκ hk hS hs hm,
    h₂.no_rank hw hB hκ hk hS hs hm h₁⟩

end Michael.Internal
