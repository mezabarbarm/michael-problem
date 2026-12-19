module

public import Michael.Model.GroundSumProper
public import Michael.Model.GroundSumContinuum
public import Michael.Forcing.GroundHistorySuccessor

/-! # The one-coordinate master extension for the actual internal iteration -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R b S L π T C κ K w W I i j H Z t B : M}

theorem groundSumIteration.advance (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hi : belongs i κ) (hj : isSuccessor i j)
    (hP : groundHistories P i C w) (hR : groundHistoryOrder R P T i)
    (hS : groundHistories S j C w) (hL : groundHistoryOrder L S T j)
    (hπ : groundHistoryProjection π S P i)
    (hb : groundParameters P R B) (hsB : isSubset S B) :
    groundClosedSets w B (groundMasterAdvance P R S L π) := by
  obtain ⟨P',R',b,F,hf⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hi
  obtain rfl : P' = P := extensionality fun x => (hf.histories x).trans (hP x).symm
  obtain rfl : R' = R := extensionality fun x => (hf.relation x).trans (hR x).symm
  obtain ⟨U,Q,Y,m,A,e,g,_,hg,hA,hstep,hstage⟩ := h.stage hi hf
  have hκ := hs.second.cardinal.1
  have ht := (hκ.member hi).1
  have hij : isSubset i j := fun _ h => (hj _).mpr (.inl h)
  have hjκ : isSubset j κ := by
    intro a ha
    rcases (hj a).mp ha with ha|rfl
    · exact hκ.1 i hi _ ha
    · exact hi
  have hjt := (hj.ordinal (hκ.member hi)).1
  obtain ⟨d,hd,_⟩ := ground_blank j
  have hl := h.1.isOrder hs.alphabet hjκ hjκ hjt hS hL hd
  have hp := hπ.projection hs.omega hs.alphabet h.1 hjκ hij ht hS hP hL hR
  obtain ⟨V,hv⟩ := hstage.two_step hs.omega ht hj hs.alphabet.1 hA h.1.1 hg
    hP hR hS hL hf.order.preorder hl.preorder hπ hp
  exact hv.advance hf.order hs.omega hb hsB (fun _ hg =>
    hg.sum_step_proper hf.order hstage.1 hstep hs.omega)

end Michael.Internal
