module

public import Michael.Model.GroundRankConflict
public import Michael.Model.GroundDelaySelection
public import Michael.Forcing.GroundRankCriterion

/-! # Closure for the witnesses to a failure of delay

Only a function on the stage ordinals is needed. At stage i choose witnesses
to the one threshold i for the positive reals in that stage, and bound the
stage of all these witnesses. At a continuous closed cut one may increase i
to include an arbitrary old parameter. No external countability is used.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]

def groundGapHigh (R w a i q x : M) : Prop :=
  groundUltraMono x ∧ groundGap w x a q ∧ ∃ β, graphAt R x β ∧ isSubset i β

def groundGapHighF {n : ℕ} (R w a i q x : Fin n) : Code n :=
  groundUltraMonoF x ⊓ (groundGapF w x a q ⊓ exQ
    (graphAtF R.castSucc x.castSucc (Fin.last n) ⊓ isSubsetF i.castSucc (Fin.last n)))

theorem realize_groundGapHigh {n : ℕ} (R w a i q x : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundGapHighF R w a i q x).Realize e v ↔
      groundGapHigh (v R) (v w) (v a) (v i) (v q) (v x) := by
  simp only [groundGapHighF,groundGapHigh,exQ,BoundedFormula.realize_inf,
    BoundedFormula.realize_ex,realize_groundUltraMono,realize_groundGap,
    realize_graphAt,realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

def groundGapStep (R S w a i j : M) : Prop :=
  ∀ D E, graphAt S i D → graphAt S j E → ∀ q, belongs q D → groundBairePlus w q →
    ∃ x, belongs x E ∧ groundGapHigh R w a i q x

variable [M ⊨ ZFC.theory] {R B S K κ w a F δ E : M}

/-- Simultaneous internal bounds for all the threshold stages. -/
theorem groundSmallStages.gap_steps (hS : groundSmallStages S B K κ)
    (hs : groundStageCover S B κ) (hm : groundIncreasingStages S)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hR : functionGraph R B κ) (hn : ¬groundDelay R B w κ a) :
    ∃ F, functionGraph F κ κ ∧ ∀ i j, graphAt F i j → groundGapStep R S w a i j := by
  let φ : Code 7 := belongsF 6 0 ⊓ allQ (allQ (impQ (graphAtF 2 5 7)
    (impQ (graphAtF 2 6 8) (allQ (impQ (belongsF 9 7) (impQ (groundBairePlusF 3 9)
      (exQ (belongsF 10 8 ⊓ groundGapHighF 1 3 4 5 9 10))))))))
  have eq (i j : M) : φ.Realize default (Fin.snoc (Fin.snoc ![κ,R,S,w,a] i) j) ↔
      belongs j κ ∧ groundGapStep R S w a i j := by
    simp only [φ,groundGapStep,allQ,impQ,exQ,BoundedFormula.realize_inf,
      BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
      realize_graphAt,realize_belongs,realize_groundBairePlus,realize_groundGapHigh]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize κ φ ![κ,R,S,w,a] (by
    intro i hi
    obtain ⟨D,hiD,_⟩ := hS.1.entry hi
    obtain ⟨A,hA⟩ := ground_separate D (groundBairePlusF 0 1) ![w]
    simp only [realize_groundBairePlus] at hA
    have hAK : embeds A K := (hS.2 i D hiD).2.of_subset (fun q hq => ((hA q).mp hq).1)
    let ψ : Code 7 := belongsF 6 0 ⊓ groundGapHighF 1 2 3 4 5 6
    have eq' (q x : M) : ψ.Realize default (Fin.snoc (Fin.snoc ![B,R,w,a,i] q) x) ↔
        belongs x B ∧ groundGapHigh R w a i q x := by
      simp only [ψ,BoundedFormula.realize_inf,realize_belongs,realize_groundGapHigh]
      rfl
    obtain ⟨Z,hZ,hz⟩ := ground_uniformize A ψ ![B,R,w,a,i] (by
      intro q hq
      obtain ⟨x,hx,hu,hg,hβ⟩ := groundDelay.failure hn hR hκ.cardinal.1
        (show groundBairePlus w q from ((hA q).mp hq).2) hi
      exact ⟨x,(eq' q x).mpr ⟨hx,hu,hg,hβ⟩⟩)
    simp only [eq'] at hz
    obtain ⟨Y,hY,_⟩ := hZ.range
    have hYB : isSubset Y B := by
      intro x hx
      obtain ⟨q,hqx⟩ := (hY x).mp hx
      exact (hz q x hqx).1
    obtain ⟨j,hj,hcap⟩ := hs.small_capture hS.1 hm hκ hk hYB
      ((hZ.onto hY).reverse.trans hAK)
    refine ⟨j,(eq i j).mpr ⟨hj,?_⟩⟩
    intro D' E hiD' hjE q hq hp
    obtain rfl := hS.1.single hiD' hiD
    obtain ⟨x,hqx,_⟩ := hZ.entry ((hA q).mpr ⟨hq,hp⟩)
    exact ⟨x,hcap E hjE x ((hY x).mpr ⟨q,hqx⟩),(hz q x hqx).2⟩)
  simp only [eq] at he
  exact ⟨F,hF.bounded_by (fun i j hij => (he i j hij).1),fun i j hij => (he i j hij).2⟩

theorem groundGapStep.reflected (hF : functionGraph F κ κ)
    (hstep : ∀ i j, graphAt F i j → groundGapStep R S w a i j)
    (hS : functionOn S κ) (hm : groundIncreasingStages S)
    (hκ : ordinalSet κ) (hδ : belongs δ κ)
    (hclosed : groundClosedFunction F δ) (hc : groundStageContinuousAt S δ)
    (hE : graphAt S δ E) :
    ∀ i, belongs i δ → ∀ q, belongs q E → groundBairePlus w q →
      ∃ x, belongs x E ∧ groundGapHigh R w a i q x := by
  intro i hi q hq hp
  obtain ⟨k,hk,D,hkD,hqD⟩ := hc E hE q hq
  have hδo := hκ.member hδ
  have hmax : ∃ l, belongs l δ ∧ isSubset i l ∧ isSubset k l := by
    rcases ground_ordinal_compare (hδo.member hi) (hδo.member hk) with h|rfl|h
    · exact ⟨k,hk,(hδo.member hk).1 i h,fun _ e => e⟩
    · exact ⟨i,hi,fun _ e => e,fun _ e => e⟩
    · exact ⟨i,hi,fun _ e => e,(hδo.member hi).1 k h⟩
  obtain ⟨l,hl,hil,hkl⟩ := hmax
  obtain ⟨U,hlU,_⟩ := hS.entry (hκ.1 δ hδ l hl)
  obtain ⟨j,hj,hlj,_⟩ := hF.2 l (hκ.1 δ hδ l hl)
  obtain ⟨V,hjV,_⟩ := hS.entry hj
  obtain ⟨x,hx,hu,hg,β,hxβ,hlβ⟩ := hstep l j hlj U V hlU hjV q
    (hm k l D U hkD hlU hkl q hqD) hp
  exact ⟨x,hm j δ V E hjV hE (hδo.1 j (hclosed l j hl hlj)) x hx,hu,hg,β,hxβ,
    fun z hz => hlβ z (hil z hz)⟩

end Michael.Internal
