module

public import Michael.Forcing.GroundMichaelPositiveModel
public import Michael.Model.GroundMichaelTailOnly
import all Michael.Forcing.GroundReduction

/-! # Non-derivability in the Hilbert calculus

The two theorems ruling out a proof of nonexistence are unconditional.
The opposite direction is reduced to the concrete tail program in
GroundMichaelTailOnly.  Theorems about the object theory are stated
using the public derivation predicate, not by conflating validity and
derivability or by assuming completeness of a particular calculus.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal

local notation "Derivable" => BooleanValued.SetTheory.Theory.Provable ZFC.theory

/-- Ordinary semantic soundness for the membership language. -/
theorem models_of_derivation {T : language.Theory} {φ : language.Sentence}
    (d : BooleanValued.SetTheory.Theory.Provable T φ) : T ⊨ᵇ φ := by
  apply _root_.FirstOrder.Language.Theory.models_sentence_iff.mpr
  intro M
  apply (ordinary_sentence φ).mp
  exact BooleanValued.FirstOrder.Theory.Provable.isTrue
    (ordinaryInterpretation M) (ordinary_lawful M)
    (fun ψ hψ => (ordinary_sentence ψ).mpr (M.is_model.realize_of_mem ψ hψ)) d

theorem noMichael_not_derivable : ¬Derivable noMichaelF :=
  fun d => not_models_noMichael (models_of_derivation d)

theorem nonexistence_of_regularMichael_not_derivable : ¬Derivable regularMichaelF.not :=
  fun d => not_models_not_regularMichael (models_of_derivation d)

theorem michael_hilbert_independence_of_negative
    (hneg : (insert noMichaelF ZFC.theory).IsSatisfiable) :
    (¬Derivable regularMichaelF ∧ ¬Derivable regularMichaelF.not) ∧
    (¬Derivable noMichaelF ∧ ¬Derivable noMichaelF.not) := by
  obtain ⟨⟨h,_⟩,_,h'⟩ := michael_semantic_independence_of_negative hneg
  exact ⟨⟨fun d => h (models_of_derivation d),nonexistence_of_regularMichael_not_derivable⟩,
    noMichael_not_derivable,fun d => h' (models_of_derivation d)⟩

theorem michael_hilbert_independence_of_programs
    (hbridge : ∀ (M : Type) [language.Structure M] [M ⊨ ZFC.theory] [Countable M],
      ∀ w W K κ I C T P R t : M,
      ∀ hs : groundIndexSystem w W K κ I C,
      ∀ h : groundSumIteration w K κ C T P R t,
        groundTailProgramScheme T C w κ) :
    (¬Derivable regularMichaelF ∧ ¬Derivable regularMichaelF.not) ∧
    (¬Derivable noMichaelF ∧ ¬Derivable noMichaelF.not) :=
  michael_hilbert_independence_of_negative
    (michael_relative_satisfiability_of_programs zfcCH_satisfiable hbridge).2

end Michael.Internal

