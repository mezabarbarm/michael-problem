module

public import Michael.Forcing.GroundBooleanCH
public import Michael.Forcing.GroundMichaelRegularSentence

/-! # Unconditional positive model; both semantic directions from the negative model

The Boolean construction supplies the starting CH model in Lean.
A model with no Michael space is still an explicit input to the
independence implication. No negative model is assumed for the
positive conclusion, including the regular T1 conclusion.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal

theorem regularMichael_satisfiable :
    (insert regularMichaelF ZFC.theory).IsSatisfiable :=
  regularMichael_satisfiable_of_CH zfcCH_satisfiable

theorem michael_satisfiable :
    (insert noMichaelF.not ZFC.theory).IsSatisfiable := by
  classical
  let N := zfcCH_satisfiable.some
  have hz : N ⊨ zfcCH := inferInstance
  exact michael_satisfiable_of_model ((model_zfcCH_iff N).mp hz).1 (michael_positive N hz)

theorem not_models_noMichael : ¬(ZFC.theory ⊨ᵇ noMichaelF) := by
  rw [_root_.FirstOrder.Language.Theory.models_iff_not_satisfiable, Set.union_singleton]
  exact not_not.mpr michael_satisfiable

theorem not_models_not_regularMichael : ¬(ZFC.theory ⊨ᵇ regularMichaelF.not) := by
  classical
  intro hn
  let N := zfcCH_satisfiable.some
  have hz : N ⊨ zfcCH := inferInstance
  let : N ⊨ ZFC.theory := ((model_zfcCH_iff N).mp hz).1
  exact (_root_.FirstOrder.Language.Sentence.realize_not N).mp (hn.realize_sentence N)
    ((realize_regularMichael N).mpr (regularMichael_of_CH hz))

theorem michael_semantic_independence_of_negative
    (hneg : (insert noMichaelF ZFC.theory).IsSatisfiable) :
    (¬(ZFC.theory ⊨ᵇ regularMichaelF) ∧ ¬(ZFC.theory ⊨ᵇ regularMichaelF.not)) ∧
    (¬(ZFC.theory ⊨ᵇ noMichaelF) ∧ ¬(ZFC.theory ⊨ᵇ noMichaelF.not)) := by
  classical
  refine ⟨⟨?_,not_models_not_regularMichael⟩,not_models_noMichael,?_⟩
  · rw [_root_.FirstOrder.Language.Theory.models_iff_not_satisfiable, Set.union_singleton]
    exact not_not.mpr (not_regularMichael_satisfiable_of_noMichael hneg)
  · intro hn
    let N := hneg.some
    have hz : N ⊨ insert noMichaelF ZFC.theory := inferInstance
    let : N ⊨ ZFC.theory := ⟨fun φ hφ => hz.realize_of_mem _ (Set.mem_insert_of_mem _ hφ)⟩
    exact (_root_.FirstOrder.Language.Sentence.realize_not N).mp (hn.realize_sentence N)
      (hz.realize_of_mem _ (Set.mem_insert _ _))

end Michael.Internal

