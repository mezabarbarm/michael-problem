module

public import Michael.Model.GroundTailChartBlocks
public import Michael.Forcing.GroundCSLaverMaps
public import Michael.Forcing.GroundCSLaverWordCaptureMaps

/-! # Simultaneous choice of one countable hull and its adjacent blocks

Prepare the words, tops, names and all reading maps before asking for
local master conditions. The one hull obtained is sufficient for all
successive cuts of the clock, including internal nonstandard cuts. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w γ δ S L J A D E b B W F d m O g h' : M}

theorem groundChartWords.build (hwd : groundChartWords w S L b B W A D E F)
    (h : GroundTailCharts w γ δ S L J A D E) (hw : omegaSet w) (hl : preorderOn S L)
    (hist : ∀ x, belongs x S → functionOn x δ) (hi : GroundTailIntervals w J A D)
    (hmst : groundChartMaster w S J A D) (hF : functionOn F w)
    (hhist : ∀ n j Q, graphAt J n j → graphAt A n Q → ∀ x, belongs x Q → functionOn x j)
    (hO : groundLabelAlphabet w B O) (hg : groundWidth w g) (hh : groundWidth w h')
    (hd : groundWidth w d)
    (hgh : ∀ i a b, graphAt g i a → graphAt h' i b → ∀ W, groundProduct W b b → embeds W a)
    (hhd : ∀ i a b, graphAt h' i a → graphAt d i b → ∀ W, groundProduct W b b → embeds W a)
    (hm : groundLaverCutoffs w d m) :
    ∀ e P R, isEmptySet e → graphAt A e P → graphAt D e R →
        ∀ r q, belongs r S → belongs q P → ∃ U p, groundCSEval U ∧ isSubset w U ∧
          embeds U w ∧ belongs r U ∧ groundMasterOn P R U p ∧ graphAt R p q ∧
          groundDiagramBlocks w U S L b B W O g d m A D E F := by
  obtain ⟨T,ht⟩ := hwd.tops h hF
  obtain ⟨G,hbanks⟩ := ht.banks h hl hw hist hi hd hm hF
  obtain ⟨Y,pick⟩ := hmst
  obtain ⟨M₀,hGM,hM⟩ := ground_transitive_bound G
  obtain ⟨V,hV⟩ := doubleton_exists A J
  obtain ⟨V',hV'⟩ := doubleton_exists G V
  obtain ⟨V'',hV''⟩ := doubleton_exists Y V'
  obtain ⟨Z,hZ,hZt⟩ := ground_transitive_bound V''
  have hYZ := hZt _ hZ _ ((hV'' Y).mpr (.inl rfl))
  have hVZ' := hZt _ hZ _ ((hV'' V').mpr (.inr rfl))
  have hGZ := hZt _ hVZ' _ ((hV' G).mpr (.inl rfl))
  have hVZ := hZt _ hVZ' _ ((hV' V).mpr (.inr rfl))
  have hAZ := hZt _ hVZ _ ((hV A).mpr (.inl rfl))
  have hJZ := hZt _ hVZ _ ((hV J).mpr (.inr rfl))
  obtain ⟨Y',hZY',hcap⟩ := groundClosedSets.word_capture_maps hw h.carriers h.orders ht.1 S Z
  obtain ⟨X,hyX,hX,hread⟩ := groundCSRead.maps hw hO hg hh hd hgh hhd h.carriers h.orders ht.1
    (fun n P R c _ hP hR hc => ⟨ht.order h hF hP hR hc,hi.laver n P R hP hR⟩) M₀ Y'
  have hZX : isSubset Z X := fun a ha => hyX a (hZY' a ha)
  have hcl := (groundClosedSets.cs_eval hw hX).and hw ((hcap X hX hyX).and hw
    (hread.and hw ((groundClosedSets.constant hw (hZX _ hJZ)).and hw
      ((groundClosedSets.constant hw (hZX _ hAZ)).and hw (groundClosedSets.constant hw (hZX _ hGZ))))))
  intro e P R he hP hR r q hr hq
  obtain ⟨U,p,⟨hev,cap,read,hJ,hA,hG⟩,hwU,hu,hru,hmas,hpq,hadv⟩ :=
    pick X _ (hX Y (hZX _ hYZ)) hX hcl e P R he hP hR r q hr hq
  have hew : belongs e w := by
    obtain ⟨e',hew,hee⟩ := hw.1.1
    obtain rfl := he.unique hee
    exact hew
  have heU := hwU _ hew
  exact ⟨U,p,hev,hwU,hu,hru,hmas,hpq,hbanks.blocks h hl hist hi hF hhist ht hM hGM hev hwU
    (hJ _ heU) (hA _ heU) (hG _ heU) hadv read cap⟩

end Michael.Internal
