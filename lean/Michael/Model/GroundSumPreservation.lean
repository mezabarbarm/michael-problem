module

public import Michael.Model.GroundSumIteration
public import Michael.Forcing.GroundProperChain
public import Michael.Forcing.GroundRankCriterion

/-!
# Cardinal preservation for the internal sum iteration, given properness

The order from the internal recursion already has small label sets.
Thus properness of this order suffices for the chain bound, capture
and preservation of all ground cardinals. For the full conclusion
the rank principle still has to be forced by the top condition.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b T C w W K κ I : M}

theorem groundSumIteration.chain (h : groundSumIteration w K κ C T P R b)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w) : groundChainBound P R K := by
  obtain ⟨ht,he,hh,hr,_,ho⟩ := h
  exact hs.chain_of_proper ht hh hr ho.preorder he hp

theorem groundSumIteration.preserves (h : groundSumIteration w K κ C T P R b)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w) :
    groundCardinalPreservation P R b := by
  have ho := h.2.2.2.2.2
  exact ho.preserves_of_capture hs.omega hs.first (h.chain hs hp)
    (hp.capture ho.preorder hs.omega hs.first)

theorem groundSumIteration.conclusion_of_rank (h : groundSumIteration w K κ C T P R b)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hr : groundForces P R groundRankPrincipleF b default) : groundConclusion P R b := by
  have ho := h.2.2.2.2.2
  exact ⟨groundForces.noMichael_of_rank ho ho.2.2.2.1 hr,h.preserves hs hp⟩

theorem groundSumIteration.extension_of_rank (h : groundSumIteration w K κ C T P R b)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hr : groundForces P R groundRankPrincipleF b default) : groundExtension M :=
  ⟨P,R,b,h.2.2.2.2.2,h.conclusion_of_rank hs hp hr⟩

end Michael.Internal
