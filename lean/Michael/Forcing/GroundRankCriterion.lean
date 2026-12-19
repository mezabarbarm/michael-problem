module

public import Michael.Forcing.GroundCompactBound
public import Michael.Forcing.GroundPreservation

/-! # A closed first-order criterion forcing the absence of Michael spaces -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

def groundRankPrinciple (M : Type u) [language.Structure M] : Prop :=
  ∃ w B K κ : M, omegaSet w ∧ baireSpace B w ∧ groundHartogs w K ∧ groundHartogs K κ ∧
    embeds B κ ∧ groundSmallBounded B w K ∧ ∀ R, ¬groundRankData R B w κ

def groundRankPrincipleF : language.Sentence :=
  exQ (exQ (exQ (exQ (omegaSetF 0 ⊓ (baireSpaceF 1 0 ⊓
    (groundHartogsF 0 2 ⊓ (groundHartogsF 2 3 ⊓ (embedsF 1 3 ⊓
      (groundSmallBoundedF 1 0 2 ⊓ allQ (notQ (groundRankDataF 4 1 0 3)))))))))))

theorem realize_groundRankPrinciple (M : Type u) [language.Structure M] :
    (M ⊨ groundRankPrincipleF) ↔ groundRankPrinciple M := by
  change BoundedFormula.Realize groundRankPrincipleF (default : Empty → M)
    (default : Fin 0 → M) ↔ _
  simp only [groundRankPrincipleF,groundRankPrinciple,allQ,exQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_omegaSet,realize_baireSpace,realize_groundHartogs,
    realize_embeds,realize_groundSmallBounded,realize_groundRankData]
  rfl

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]

theorem groundRankPrinciple.noMichael (h : groundRankPrinciple M) : noMichael M := by
  obtain ⟨w,B,K,κ,hw,hB,hK,hκ,hBκ,hbound,hn⟩ := h
  exact ground_no_michael_of_no_rank hw hK hκ hB hBκ hbound hn

theorem groundForces.noMichael_of_rank {P R t p : M} (ho : forcingOrder P R t)
    (hp : belongs p P) (h : groundForces P R groundRankPrincipleF p default) :
    groundForces P R noMichaelF p default := by
  have himp := ho.forces_of_models hp (groundRankPrincipleF.imp noMichaelF) (by
    intro N _ hN
    let : N ⊨ ZFC.theory := hN
    change (N ⊨ groundRankPrincipleF) → (N ⊨ noMichaelF)
    intro h
    exact (realize_noMichael N).mpr ((realize_groundRankPrinciple N).mp h).noMichael)
  exact himp.2 p hp (ho.1 p hp) h

theorem forcingOrder.conclusion_of_rank {P R t w K : M} (ho : forcingOrder P R t)
    (hw : omegaSet w) (hK : groundHartogs w K) (hc : groundChainBound P R K)
    (hcap : groundCountableCapture P R w K)
    (hn : groundForces P R groundRankPrincipleF t default) : groundConclusion P R t :=
  ho.conclusion_of_capture hw hK hc hcap (groundForces.noMichael_of_rank ho ho.2.2.2.1 hn)

end Michael.Internal
