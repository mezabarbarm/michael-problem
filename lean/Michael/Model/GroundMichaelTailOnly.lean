module

public import Michael.Model.GroundTailFactorCertificate
public import Michael.Model.GroundMichaelAssemblySecondClosed

/-! # Independence reduces to the countably cofinal tail construction

The properness, cardinal preservation, rank reflection and both compact
families have been discharged for the concrete iteration. This theorem
is conditional on the remaining serial tail program, not on either
compact-family conclusion.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]

theorem groundExtension_of_ch_programs
    (hCH : M ⊨ zfcCH)
    (hbridge : ∀ w W K κ I C T P R t : M,
      ∀ hs : groundIndexSystem w W K κ I C,
      ∀ h : groundSumIteration w K κ C T P R t,
        groundTailProgramScheme T C w κ) :
    groundExtension M := by
  apply groundExtension_of_ch_programs_and_second hCH
  intro w W K κ I C T P R t hs h
  exact ⟨hbridge w W K κ I C T P R t hs h,h.second_compact_cuts_closed hs⟩

theorem michael_relative_satisfiability_of_programs
    (hbase : zfcCH.IsSatisfiable)
    (hbridge : ∀ (M : Type) [language.Structure M] [M ⊨ ZFC.theory] [Countable M],
      ∀ w W K κ I C T P R t : M,
      ∀ hs : groundIndexSystem w W K κ I C,
      ∀ h : groundSumIteration w K κ C T P R t,
        groundTailProgramScheme T C w κ) :
    (insert noMichaelF.not ZFC.theory).IsSatisfiable ∧
      (insert noMichaelF ZFC.theory).IsSatisfiable := by
  apply michael_relative_satisfiability_of_negative hbase
  intro M _ _ hCH
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp hCH).1
  exact groundExtension_of_ch_programs hCH (hbridge M)

end Michael.Internal
