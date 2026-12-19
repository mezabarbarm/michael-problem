module

public import Michael.Model.GroundDiagramBlocks
public import Michael.Model.GroundDiagramInitial
public import Michael.Model.GroundTailFactorDiagram

/-!
# Constructing a tail program using countably many prepared blocks

The initial prefix is localized before choosing a master or the final lists.
The common slalom contains these initial lists and also covers appropriate
tails from every block. No generic is chosen in the assembly.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w γ δ S L b B W J A D E F f g d m O : M}

theorem GroundTailCharts.program_of_blocks (h : GroundTailCharts w γ δ S L J A D E)
    (hw : omegaSet w) (hl : preorderOn S L) (hb : belongs b S)
    (hist : ∀ x, belongs x S → functionOn x δ)
    (ht : groundDecisionTable L b w B W)
    (hO : functionOn O w) (he : ∀ i V, graphAt O i V → groundPossibilities L b B W i V)
    (hf : groundWidth w f) (hg : groundWidth w g)
    (hfg : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (hd : groundWidth w d) (hm : groundLaverCutoffs w d m)
    (hF : functionOn F w)
    (hwords : ∀ n P R π Y, graphAt A n P → graphAt D n R → graphAt E n π → graphAt F n Y →
      ∃ c X N, ∃ ho : forcingOrder P R c, groundWordTables ho π S L w b B W X N Y)
    (hlav : ∀ n P R, graphAt A n P → graphAt D n R → groundLaver P R w)
    (hbuild : ∀ e P R, isEmptySet e → graphAt A e P → graphAt D e R →
        ∀ r q, belongs r S → belongs q P → ∃ U p, groundCSEval U ∧ isSubset w U ∧
          embeds U w ∧ belongs r U ∧ groundMasterOn P R U p ∧ graphAt R p q ∧
          groundDiagramBlocks w U S L b B W O g d m A D E F) :
    ∃ X N C O', GroundTailProgram S L w γ δ X N C O' ∧ groundTailRows L w b B W f X N O' := by
  obtain ⟨e,hew,he0⟩ := hw.1.1
  have hj : functionOn J w := ⟨δ,h.cuts⟩
  obtain ⟨i,hi,_⟩ := hj.entry hew
  obtain ⟨P,hP,_⟩ := h.carriers.entry hew
  obtain ⟨R,hR,_⟩ := h.orders.entry hew
  obtain ⟨π,hπ,_⟩ := h.maps.entry hew
  obtain ⟨Y,hY,_⟩ := hF.entry hew
  obtain ⟨c,X,N,ho,old⟩ := hwords e P R π Y hP hR hπ hY
  have hπ' := (h.atCut e i P R π hi hP hR hπ).projection
  obtain ⟨r,q,M₀,hr,hq,hM,hseed⟩ := old.diagram_seed hw hl hb ht hπ' (hlav e P R hP hR) hg hew
  obtain ⟨U,p,hU,hwU,hu,hru,hmast,hpq,hbanks⟩ := hbuild e P R he0 hP hR r q hr hq
  obtain ⟨H,hH,hsub,hsel⟩ := groundSlalom.word_select hw hf hg hfg hu hM
  obtain ⟨V,hV⟩ := hseed U H p hru hmast hpq hsub
  have hstep := hbanks.transitions hw hl ht hO he hm hU hwU hj h.carriers h.orders h.maps hF
    hH.1 (fun _ _ _ ho A hcs => hsel _ _ _ ho d m O A hd hm hcs)
  exact h.program hw hl hb hist ht hu hH.1 (fun n K a h₁ h₂ => hH.2 n K h₁ a h₂)
    ⟨e,i,p,V,he0,P,R,π,Y,hi,hP,hR,hπ,hY,hV⟩ hstep

end Michael.Internal
