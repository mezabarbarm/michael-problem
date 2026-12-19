module

public import Michael.Model.GroundTailChartTops
public import Michael.Model.GroundTailFactorList
public import Michael.Model.GroundDiagramBlocks

/-! # Local master requests for consecutive cuts in a tail diagram -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]

def groundChartAdvances (w J A D U : M) : Prop :=
  ∀ n l i j P R Q Z τ, belongs n w → isSuccessor n l → graphAt J n i → graphAt J l j →
    graphAt A n P → graphAt D n R → graphAt A l Q → graphAt D l Z →
    belongs i U → belongs j U → belongs P U → belongs Q U →
    groundHistoryProjection τ Q P i → GroundProjection τ Q Z P R →
    groundLocalAdvance P R Q Z τ U

def groundChartMaster (w S J A D : M) : Prop :=
  ∃ Y, ∀ X (pred : M → Prop), isSubset Y X → transitiveSet X → groundClosedSets w X pred →
    ∀ e P R, isEmptySet e → graphAt A e P → graphAt D e R →
    ∀ r q, belongs r S → belongs q P → ∃ U p, pred U ∧ isSubset w U ∧ embeds U w ∧
      belongs r U ∧ groundMasterOn P R U p ∧ graphAt R p q ∧ groundChartAdvances w J A D U

end Michael.Internal
