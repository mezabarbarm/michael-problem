module

public import Michael.Model.GroundMichaelAssemblyReady
public import Michael.Model.GroundMichaelAssemblySecond

/-! # The two compact constructions for the actual sum iteration

The second construction no longer assumes a selector-reading theorem
or an ultrafilter uniformity scheme. Both compact conclusions use
factor Laver for the subsequent tails; this file does not assert that
the limit iteration has that property.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 900000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
  {w W K κ I C T H Z t : M}

theorem groundSumIteration.second_compact_cuts_closed
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) :
    groundSecondCompactScheme T C w κ H Z t h.2.2.2.2.2 := by
  apply h.second_compact_cuts hs
  intro N _ _ _
  exact groundUltraReadyScheme.proved N

theorem groundSumIteration.both_compact_cuts
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) :
    groundCompactScheme T C w κ H Z t h.2.2.2.2.2 :=
  h.compactScheme_of_second hs (h.second_compact_cuts_closed hs)

end Michael.Internal
