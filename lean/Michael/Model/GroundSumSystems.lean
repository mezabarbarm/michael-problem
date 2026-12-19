module

public import Michael.Forcing.GroundClimb
public import Michael.Model.GroundSumSimultaneous

/-! # Simultaneous hypotheses of the interval theorem for the sum iteration -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {T C κ K w W I H Z t D V A : M}

theorem groundSumIteration.systems (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (ha : groundHistoryParameters κ C w D V A) :
    groundClosedSets w A (groundMasterSystem T C w κ K) :=
  ha.systems hs.omega hs.second.cardinal.1 hs.alphabet h.1
    (fun _ hi hiκ _ _ hP => h.separative hs hiκ hi.1 hP.1 hP.2)
    (h.simultaneous hs ha)

end Michael.Internal
