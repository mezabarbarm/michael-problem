module

public import Michael.Forcing.GroundRelativeLaver
public import Michael.Forcing.GroundNestedPrefixes
public import Michael.Forcing.GroundHistorySuccessor
public import Michael.Model.GroundSumLaver

/-! # Relative Laver at adjacent prefixes of the internal Michael iteration -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R b S L c T C κ K w W I i j H Z t F J π : M}

/-- It suffices to have countable masters for the earlier prefix. -/
theorem groundSumIteration.successor_relative_laver (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hi : belongs i κ) (hj : isSuccessor i j)
    (hf : groundPrefixStage H Z T C w i P R b F)
    (hg : groundPrefixStage H Z T C w j S L c J)
    (hπ : groundHistoryProjection π S P i)
    (hm : groundMasterSupply P R w) :
    groundRelativeLaver hf.order L π w := by
  obtain ⟨U,Q,Y,m,A,e,g,_,hT,hA,hstep,hstage⟩ := h.stage hi hf
  have hκ := hs.second.cardinal.1
  have ht := (hκ.member hi).1
  have hij : isSubset i j := fun _ h => (hj _).mpr (.inl h)
  have hjκ : isSubset j κ := by
    intro a ha
    rcases (hj a).mp ha with ha|rfl
    · exact hκ.1 i hi _ ha
    · exact hi
  have hp := hπ.projection hs.omega hs.alphabet h.1 hjκ hij ht
    hg.histories hf.histories hg.relation hf.relation
  obtain ⟨V,hv⟩ := hstage.two_step hs.omega ht hj hs.alphabet.1 hA h.1.1 hT
    hf.histories hf.relation hg.histories hg.relation hf.order.preorder hg.order.preorder hπ hp
  apply hv.relative_laver hf.order
  intro G hG
  let _ := hG.zfc hf.order
  have hk := hG.first_of_capture hf.order hs.omega hs.first
    (hm.countable_capture hf.order.preorder hs.omega hs.first)
  obtain ⟨ho,_,_,hc⟩ := hG.sum_step hf.order hstage.1 hstep
  exact hc.laver (hG.embed_omega hf.order hs.omega) hk ho

/-- Form the actual restriction map and supply the prefix masters by
projection from the full order. No separate assumption on the iterand. -/
theorem groundSumIteration.adjacent_relative_laver (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply H Z w)
    (hi : belongs i κ) (hj : isSuccessor i j)
    (hf : groundPrefixStage H Z T C w i P R b F)
    (hg : groundPrefixStage H Z T C w j S L c J) :
    ∃ π, groundHistoryProjection π S P i ∧ groundRelativeLaver hf.order L π w := by
  have hij : isSubset i j := fun _ h => (hj _).mpr (.inl h)
  obtain ⟨π,hπ,_⟩ := ground_history_projection hg.histories hf.histories hij
  exact ⟨π,hπ,h.successor_relative_laver hs hi hj hf hg hπ
    (hf.proj.masters h.2.2.2.2.2.preorder hf.onto hm)⟩

end Michael.Internal
