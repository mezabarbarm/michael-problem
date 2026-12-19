module

public import Michael.Model.GroundTailFactorChart
public import Michael.Forcing.GroundPrefixWords

/-! # An internal sequence of decision tables for the genuine tail cuts

The orders at the cuts need not be layers of a new iteration in the
extension.  Use their three given internal graphs and first-order codes
for checked words, and leave the choice of a top unrestricted. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {k : ℕ}
variable {w γ δ S L J A D E b B W F n P R π Y : M}

def groundChartWordAt (w L b B W A D E n Y : M) : Prop :=
  ∃ P R π c X N, graphAt A n P ∧ graphAt D n R ∧ graphAt E n π ∧ forcingOrder P R c ∧
    groundPrefixWords P R c π w L b B W X N Y

def groundChartWordAtF (w L b B W A D E n Y : Fin k) : Code k := groundReindex
  (exQ (exQ (exQ (exQ (exQ (exQ (graphAtF 5 8 10 ⊓ (graphAtF 6 8 11 ⊓
    (graphAtF 7 8 12 ⊓ (forcingOrderF 10 11 13 ⊓
      groundPrefixWordsF 10 11 13 12 0 1 2 3 4 14 15 9))))))))))
    ![w,L,b,B,W,A,D,E,n,Y]

theorem realize_groundChartWordAt (w L b B W A D E n Y : Fin k) (e : Empty → M) (v : Fin k → M) :
    (groundChartWordAtF w L b B W A D E n Y).Realize e v ↔
      groundChartWordAt (v w) (v L) (v b) (v B) (v W) (v A) (v D) (v E) (v n) (v Y) := by
  simp only [groundChartWordAtF,groundChartWordAt,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_forcingOrder,
    realize_groundPrefixWords]
  rfl

def groundChartWords (w S L b B W A D E F : M) : Prop :=
  ∀ n Y, graphAt F n Y → groundChartWordAt w L b B W A D E n Y ∧
    ∃ π P, graphAt E n π ∧ graphAt A n P ∧ functionGraph π S P

variable [M ⊨ ZFC.theory] [Countable M]

theorem GroundTailCharts.word_tables (h : GroundTailCharts w γ δ S L J A D E)
    (hl : preorderOn S L) (hw : omegaSet w) (ht : groundDecisionTable L b w B W)
    (hf : groundFiniteRows L b w B W)
    (tops : ∀ n P R, graphAt A n P → graphAt D n R → ∃ c, forcingOrder P R c) :
    ∃ F, functionOn F w ∧ groundChartWords w S L b B W A D E F := by
  obtain ⟨F,hF,he⟩ := ground_uniformize w (groundChartWordAtF 0 1 2 3 4 5 6 7 8 9)
    ![w,L,b,B,W,A,D,E] (by
      intro n hn
      obtain ⟨i,_,hi,_⟩ := h.cuts.2 n hn
      obtain ⟨P,hP,_⟩ := h.carriers.entry hn
      obtain ⟨R,hR,_⟩ := h.orders.entry hn
      obtain ⟨π,hπ,_⟩ := h.maps.entry hn
      obtain ⟨c,ho⟩ := tops n P R hP hR
      have pr := (h.atCut n i P R π hi hP hR hπ).projection
      obtain ⟨X,N,hn'⟩ := ht.word_names pr hl ho hw
      obtain ⟨Y,hy⟩ := hn'.internal_tables pr hl hw hf
      exact ⟨Y,(realize_groundChartWordAt _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨P,R,π,c,X,N,hP,hR,hπ,ho,(groundPrefixWords.iff ho pr hl).mpr hy⟩⟩)
  refine ⟨F,hF,fun n Y hY => ?_⟩
  have hW : groundChartWordAt w L b B W A D E n Y :=
    (realize_groundChartWordAt _ _ _ _ _ _ _ _ _ _ _ _).mp (he n Y hY)
  refine ⟨hW,?_⟩
  obtain ⟨P,R,π,_,_,_,hP,hR,hπ,_⟩ := hW
  obtain ⟨i,_,hi,_⟩ := h.cuts.2 n (hF.domain hY)
  exact ⟨π,P,hπ,hP,(h.atCut n i P R π hi hP hR hπ).projection.graph⟩

theorem groundChartWords.tables (hwd : groundChartWords w S L b B W A D E F)
    (h : GroundTailCharts w γ δ S L J A D E) (hl : preorderOn S L) :
    ∀ n P R π Y, graphAt A n P → graphAt D n R → graphAt E n π → graphAt F n Y →
      ∃ c X N, ∃ ho : forcingOrder P R c, groundWordTables ho π S L w b B W X N Y := by
  intro n P R π Y hP hR hπ hY
  obtain ⟨P',R',π',c,X,N,hP',hR',hπ',ho,hW⟩ := (hwd n Y hY).1
  obtain rfl := h.carriers.single hP hP'
  obtain rfl := h.orders.single hR hR'
  obtain rfl := h.maps.single hπ hπ'
  obtain ⟨i,_,hi,_⟩ := h.cuts.2 n (h.carriers.domain hP)
  have pr := (h.atCut n i P R π hi hP hR hπ).projection
  exact ⟨c,X,N,ho,(groundPrefixWords.iff ho pr hl).mp hW⟩

end Michael.Internal
