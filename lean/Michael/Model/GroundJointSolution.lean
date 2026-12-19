module

public import Michael.Model.GroundJointPrograms
public import Michael.Model.GroundTailFactorClock
public import Michael.Model.GroundJointCharts
public import Michael.Model.GroundSumLocalChartMaster

/-!
# The Laver property for the genuine quotients of the sum iteration

We induct internally on the *right* endpoint, simultaneously for all
bases and generics. At a countable limit the projections to earlier
cuts have the Laver property. Their intervening quotients have it as
well, by the same induction hypothesis at smaller right endpoints.
We choose the word tables and banks before the hull, solve the
resulting serial construction inside the extension, then apply the
tail fusion theorem to realize a single condition.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w T C W₀ I κ K X Y t : M}


theorem groundSumIteration.all_intervals (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C) : groundAllIntervals T C w κ := by
  apply h.all_intervals_of_joint_programs hs
  intro β hβ hj ih γ hγ P R b S L π hP hS hπ ho G hg Q Z k p hp B W ht hr f hf
  let _ := hg.zfc ho
  let _ : Countable (hg.Extension ho.preorder) := (hg.interpret_surjective ho.preorder).countable
  have hκ := hs.second.cardinal.1
  have hβo := hκ.member hβ
  have hβκ := hκ.1 β hβ
  obtain ⟨J,A,D,E,hcharts,book,hi⟩ := h.tail_clocks hs hP hβo hγ hβκ hS hπ k hj ih
  have hmst := h.chart_master hs hP (hβo.member hγ) hβo (hβo.1 _ hγ) hβκ hS k hcharts book
  exact hcharts.program_of_master (hg.embed_omega ho hs.omega) k.preorder hp
    (k.active_functions hS) ht hr hf hi (book.hist hcharts) hmst

theorem groundSumIteration.certified_tail_limits (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C) : groundTailLimitScheme T C w κ :=
  (h.all_intervals hs).tail_limits

end Michael.Internal
