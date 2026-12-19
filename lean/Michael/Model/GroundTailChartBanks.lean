module

public import Michael.Model.GroundTailChartAdvances
public import Michael.Forcing.GroundRelativeLaverPredensityBank

/-! # Choosing the adjacent banks before choosing the countable hull

All witnesses are collected by internal uniformization.  The query for
each bank mentions only two successive cuts, with their actual orders,
projections, synchronized tops, and the two fixed tables. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w γ δ S L J A D E b B W F T d m G : M}

def groundChartBankAt (w S L b B W d m J A D E F T n V : M) : Prop :=
  ∃ l i P R π Y c X₀ N₀ Q Z σ Y' τ X',
    isSuccessor n l ∧
    graphAt J n i ∧
    graphAt A n P ∧
    graphAt D n R ∧
    graphAt E n π ∧
    graphAt F n Y ∧
    graphAt T n c ∧
    groundPrefixWords P R c π w L b B W X₀ N₀ Y ∧
    graphAt A l Q ∧
    graphAt D l Z ∧
    graphAt E l σ ∧
    graphAt F l Y' ∧
    groundHistoryProjection τ Q P i ∧
    groundProduct X' S Q ∧
    groundWordBank P R c w L b B W σ Z τ Y' S d m π X₀ N₀ X' V

private def bankChartF : Code 16 :=
  exQ <| exQ <| exQ <| exQ <| exQ <| exQ <| exQ <| exQ <|
  exQ <| exQ <| exQ <| exQ <| exQ <| exQ <| exQ <|
    isSuccessorF 14 16 ⊓ (
    graphAtF 8 14 17 ⊓ (
    graphAtF 9 14 18 ⊓ (
    graphAtF 10 14 19 ⊓ (
    graphAtF 11 14 20 ⊓ (
    graphAtF 12 14 21 ⊓ (
    graphAtF 13 14 22 ⊓ (
    groundPrefixWordsF 18 19 22 20 0 2 3 4 5 23 24 21 ⊓ (
    graphAtF 9 16 25 ⊓ (
    graphAtF 10 16 26 ⊓ (
    graphAtF 11 16 27 ⊓ (
    graphAtF 12 16 28 ⊓ (
    groundHistoryProjectionF 29 25 18 17 ⊓ (
    groundProductF 30 1 25 ⊓ (
    groundWordBankF 18 19 22 0 2 3 4 5 27 26 29 28 1 6 7 20 23 24 30 15))))))))))))))

private theorem realize_bankChart (v : Fin 16 → M) :
    bankChartF.Realize default v ↔ groundChartBankAt (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) := by
  simp only [bankChartF,groundChartBankAt,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_isSuccessor,realize_graphAt,realize_groundPrefixWords,realize_groundHistoryProjection,
    realize_groundProduct,realize_groundWordBank]
  rfl

def groundChartBanks (w S L b B W d m J A D E F T G : M) : Prop :=
  functionOn G w ∧ ∀ n V, graphAt G n V → groundChartBankAt w S L b B W d m J A D E F T n V

variable [Countable M]

theorem groundChartTops.banks (ht : groundChartTops w L b B W A D E F T)
    (h : GroundTailCharts w γ δ S L J A D E) (hl : preorderOn S L) (hw : omegaSet w)
    (hist : ∀ x, belongs x S → functionOn x δ)
    (hi : GroundTailIntervals w J A D)
    (hd : groundWidth w d) (hm : groundLaverCutoffs w d m) (hF : functionOn F w) :
    ∃ G, groundChartBanks w S L b B W d m J A D E F T G := by
  let v : Fin 14 → M := ![w,S,L,b,B,W,d,m,J,A,D,E,F,T]
  have eq (n V : M) : bankChartF.Realize default (Fin.snoc (Fin.snoc v n) V) ↔
      groundChartBankAt w S L b B W d m J A D E F T n V := realize_bankChart _
  obtain ⟨G,hG,he⟩ := ground_uniformize w bankChartF v (by
    intro n hn
    obtain ⟨l,hlw,hnl⟩ := hw.1.2 _ hn
    obtain ⟨i,_,hni,_⟩ := h.cuts.2 n hn
    obtain ⟨j,_,hlj,_⟩ := h.cuts.2 l hlw
    obtain ⟨P,hP,_⟩ := h.carriers.entry hn
    obtain ⟨R,hR,_⟩ := h.orders.entry hn
    obtain ⟨π,hπ,_⟩ := h.maps.entry hn
    obtain ⟨Y,hY,_⟩ := hF.entry hn
    obtain ⟨c,hc,_⟩ := ht.1.entry hn
    obtain ⟨Q,hQ,_⟩ := h.carriers.entry hlw
    obtain ⟨Z,hZ,_⟩ := h.orders.entry hlw
    obtain ⟨σ,hσ,_⟩ := h.maps.entry hlw
    obtain ⟨Y',hY',_⟩ := hF.entry hlw
    obtain ⟨e,he',_⟩ := ht.1.entry hlw
    obtain ⟨ho,X₀,N₀,h₀⟩ := ht.2 n P R π Y c hP hR hπ hY hc
    obtain ⟨hz,X,N,h₁⟩ := ht.2 l Q Z σ Y' e hQ hZ hσ hY' he'
    obtain ⟨τ,hτ,pr,hlav⟩ := hi.next n l i P R Q Z hnl hni hP hR hQ hZ
    have p := h.atCut n i P R π hni hP hR hπ
    have q := h.atCut l j Q Z σ hlj hQ hZ hσ
    have comp : ∀ x u a, graphAt σ x u → graphAt π x a → graphAt τ u a := by
      intro x u a hu ha
      have hx := (show functionOn σ S from ⟨Q,q.projection.graph⟩).domain hu
      obtain ⟨a',_,ha',_⟩ := pr.graph.2 _ (q.projection.graph.value hx hu)
      obtain rfl := p.projection.graph.single hx ha
        (p.restrict.compose_functions q.restrict hτ hist x u a' hu ha')
      exact ha'
    have old := (groundPrefixWords.iff ho p.projection hl).mp h₀
    have family := (groundPrefixWords.iff hz q.projection hl).mp h₁
    obtain ⟨X',hX',_⟩ := ground_product S Q
    have hD : groundDense S L S := ⟨fun _ h => h,fun x hx => ⟨x,hx,hl.1 x hx⟩⟩
    obtain ⟨V,hV⟩ := old.bank family p.projection q.projection pr comp hl
      (hlav c ho) hX' hd hm hD
    exact ⟨V,(eq n V).mpr ⟨l,i,P,R,π,Y,c,X₀,N₀,Q,Z,σ,Y',τ,X',hnl,hni,hP,hR,hπ,hY,hc,h₀,
      hQ,hZ,hσ,hY',hτ,hX',hV⟩⟩)
  exact ⟨G,hG,fun n V hV => (eq n V).mp (he n V hV)⟩

end Michael.Internal
