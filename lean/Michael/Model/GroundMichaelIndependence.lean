module

public import Michael.Model.GroundJointSolution
public import Michael.Model.GroundMichaelAssemblySecondClosed
public import Michael.Model.GroundMichaelDerivation

/-! # Michael's problem for countable models of ZFC

The negative construction is uniform for every countable model of
ZFC + CH. The existence of the base model and the positive direction
are both theorems of this Lean development. No hypothesis about
transitivity, standard naturals, or CH of the ambient universe appears
in the final declarations.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u

/-- The forcing order and its uniform cardinal-preserving conclusion,
for any countable model of the internally formulated theory ZFC + CH. -/
theorem groundExtension_of_ch {M : Type u} [language.Structure M] [Countable M]
    (hCH : M ⊨ zfcCH) : groundExtension M := by
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp hCH).1
  apply groundExtension_of_ch_tail_and_compacts hCH
  intro w W K κ I C T P R t hs h
  exact ⟨h.certified_tail_limits hs,h.both_compact_cuts hs⟩

/-- Both sides of Michael's problem have ordinary membership-structure
models of ZFC, as seen in the ambient Lean theory. -/
theorem michael_independent_satisfiability :
    (insert noMichaelF.not ZFC.theory).IsSatisfiable ∧
      (insert noMichaelF ZFC.theory).IsSatisfiable := by
  apply michael_relative_satisfiability_of_negative zfcCH_satisfiable
  intro M _ _ hCH
  exact groundExtension_of_ch hCH

theorem noMichael_satisfiable : (insert noMichaelF ZFC.theory).IsSatisfiable :=
  michael_independent_satisfiability.2

theorem not_regularMichael_satisfiable :
    (insert regularMichaelF.not ZFC.theory).IsSatisfiable :=
  not_regularMichael_satisfiable_of_noMichael noMichael_satisfiable

local notation "Derivable" => BooleanValued.SetTheory.Theory.Provable ZFC.theory

/-- Neither existence nor nonexistence is derivable from the represented
axioms of ZFC, both for regular T1 spaces and without separation axioms. -/
theorem michael_hilbert_independence :
    (¬Derivable regularMichaelF ∧ ¬Derivable regularMichaelF.not) ∧
    (¬Derivable noMichaelF ∧ ¬Derivable noMichaelF.not) :=
  michael_hilbert_independence_of_negative noMichael_satisfiable

end Michael.Internal
