module

public import Michael.Forcing.GroundDecisionSurjection

/-!
# Cardinal preservation from countable capture and a chain bound

These two internal combinatorial properties suffice for the entire
cardinal clause of groundConclusion. The countable-model reduction
applies to a fixed sentence with parameters universally quantified,
so the theorem below imposes no external size restriction on the base.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t K w : M}

def groundCardinalPreservation (P R t : M) : Prop :=
  ∀ B, cardinalSet B → ∃ b, checkedName P t B b ∧
    groundForces P R (cardinalSetF (0 : Fin 1)) t (fun _ => b)

def groundCardinalPreservationF (P R t : Fin n) : Code n :=
  allQ (impQ (cardinalSetF (Fin.last n))
    (exQ (checkedNameF P.castSucc.castSucc t.castSucc.castSucc
        (Fin.last n).castSucc (Fin.last (n+1)) ⊓
      groundForcesF (cardinalSetF (0 : Fin 1)) P.castSucc.castSucc
        R.castSucc.castSucc t.castSucc.castSucc (fun _ => Fin.last (n+1)))))

theorem realize_groundCardinalPreservation (P R t : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCardinalPreservationF P R t).Realize a v ↔
      groundCardinalPreservation (v P) (v R) (v t) := by
  simp only [groundCardinalPreservationF,groundCardinalPreservation,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_cardinalSet,realize_checkedName,
    realize_groundForces,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_def]

def groundPreservationCriterionF : language.Sentence :=
  allQ (allQ (allQ (allQ (allQ (impQ
    (forcingOrderF 0 1 2 ⊓ (omegaSetF 3 ⊓ (groundHartogsF 3 4 ⊓
      (groundChainBoundF 0 1 4 ⊓ groundCountableCaptureF 0 1 3 4))))
    (groundCardinalPreservationF 0 1 2))))))

theorem realize_groundPreservationCriterion (M : Type u) [language.Structure M] :
    (M ⊨ groundPreservationCriterionF) ↔
      ∀ P R t w K : M, forcingOrder P R t → omegaSet w → groundHartogs w K →
        groundChainBound P R K → groundCountableCapture P R w K →
        groundCardinalPreservation P R t := by
  change BoundedFormula.Realize groundPreservationCriterionF
    (default : Empty → M) (default : Fin 0 → M) ↔ _
  simp only [groundPreservationCriterionF,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_forcingOrder,
    realize_omegaSet,realize_groundHartogs,realize_groundChainBound,
    realize_groundCountableCapture,realize_groundCardinalPreservation,and_imp]
  rfl

variable [hz : M ⊨ ZFC.theory]

/-- Every old initial ordinal remains a cardinal. In particular this
includes finite, countable and singular initial ordinals of the base. -/
theorem forcingOrder.preserves_of_capture (ho : forcingOrder P R t) (hw : omegaSet w)
    (hK : groundHartogs w K) (hc : groundChainBound P R K)
    (hcap : groundCountableCapture P R w K) : groundCardinalPreservation P R t := by
  have h : M ⊨ groundPreservationCriterionF := by
    apply valid_of_countable_models ZFC.theory _ _ hz
    intro N _ _ hN
    let : N ⊨ ZFC.theory := hN
    apply (realize_groundPreservationCriterion N).mpr
    intro Q S u v I hq hv hi hcc hct B hb
    refine ⟨_,hq.checked B,?_⟩
    apply (groundForces_iff_generics hq.preorder hq.2.2.2.1
      (cardinalSetF (0 : Fin 1)) (fun _ => hq.check B)).mpr
    intro G hg _
    exact (realize_cardinalSet _ _ _).mpr (hg.preserves_of_capture hq hv hi hcc hct hb)
  exact (realize_groundPreservationCriterion M).mp h P R t w K ho hw hK hc hcap

theorem forcingOrder.conclusion_of_capture (ho : forcingOrder P R t) (hw : omegaSet w)
    (hK : groundHartogs w K) (hc : groundChainBound P R K)
    (hcap : groundCountableCapture P R w K) (hnm : groundForces P R noMichaelF t default) :
    groundConclusion P R t :=
  ⟨hnm,ho.preserves_of_capture hw hK hc hcap⟩

end Michael.Internal
