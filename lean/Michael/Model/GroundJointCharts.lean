module

public import Michael.Model.GroundDiagramProgram
public import Michael.Model.GroundTailChartBuild

/-!
# A tail program from the projection charts and master conditions

The initial word and all bank choices are made before selecting the
master. A single slalom then works at every level of the diagram.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w γ δ S L b B W J A D E f T C W₀ I κ K X Y t : M}

theorem GroundTailCharts.program_of_master (h : GroundTailCharts w γ δ S L J A D E)
    (hw : omegaSet w) (hl : preorderOn S L) (hb : belongs b S)
    (hist : ∀ x, belongs x S → functionOn x δ)
    (ht : groundDecisionTable L b w B W) (hr : groundFiniteRows L b w B W)
    (hf : groundWidth w f) (hi : GroundTailIntervals w J A D)
    (hhist : ∀ n j Q, graphAt J n j → graphAt A n Q → ∀ x, belongs x Q → functionOn x j)
    (hmst : groundChartMaster w S J A D) :
    ∃ X N C O, GroundTailProgram S L w γ δ X N C O ∧ groundTailRows L w b B W f X N O := by
  obtain ⟨O,hO,he⟩ := ht.alphabet hl hb hr
  obtain ⟨g,hg,hfg⟩ := groundWidth.sqrt hw hf
  obtain ⟨a,ha,hga⟩ := groundWidth.sqrt hw hg
  obtain ⟨d,hd,had⟩ := groundWidth.sqrt hw ha
  obtain ⟨m,hm⟩ := groundWidth.cutoffs hw hd
  obtain ⟨F,hF,hwd⟩ := h.word_tables hl hw ht hr hi.tops
  have build := hwd.build h hw hl hist hi hmst hF hhist hO hg ha hd hga had hm
  exact h.program_of_blocks hw hl hb hist ht hO.1 he hf hg hfg hd hm hF
    (hwd.tables h hl) hi.laver build

end Michael.Internal
