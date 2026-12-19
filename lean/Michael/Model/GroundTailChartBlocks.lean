module

public import Michael.Model.GroundTailChartBanks

/-! # Passing from internally selected data to the blocks of the diagram

Different witnesses of the intermediate projection agree because the
next carrier consists of functions with the same prescribed domain.
No well-order or choice of a projection is needed in the countable hull. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w γ δ S L J A D E b B W F T d m G O M₀ g U : M}

theorem groundChartBanks.blocks (hbanks : groundChartBanks w S L b B W d m J A D E F T G)
    (h : GroundTailCharts w γ δ S L J A D E) (hl : preorderOn S L)
    (hist : ∀ x, belongs x S → functionOn x δ)
    (hi : GroundTailIntervals w J A D) (hF : functionOn F w)
    (hhist : ∀ n j Q, graphAt J n j → graphAt A n Q → ∀ x, belongs x Q → functionOn x j)
    (ht : groundChartTops w L b B W A D E F T)
    (hM : transitiveSet M₀) (hGM : belongs G M₀)
    (hU : groundCSEval U) (hwU : isSubset w U) (hJU : belongs J U) (hAU : belongs A U)
    (hGU : belongs G U) (hadv : groundChartAdvances w J A D U)
    (hread : ∀ n P R c, belongs n w → belongs n U →
      graphAt A n P → graphAt D n R → graphAt T n c →
      ∀ ho : forcingOrder P R c, groundCSRead ho w g d O M₀ U)
    (hcapt : ∀ n l P R c Q X', belongs n w → belongs l w → belongs n U → belongs l U →
      graphAt A n P → graphAt D n R → graphAt T n c → graphAt A l Q →
      groundProduct X' S Q → forcingOrder P R c → ∀ z, belongs z U → groundWordCaptureAt P R c w X' z U) :
    groundDiagramBlocks w U S L b B W O g d m A D E F := by
  intro n l hn hnl P R π Y Q Z σ Y' hP hR hπ hY hQ hZ hσ hY'
  have hlw := h.carriers.domain hQ
  obtain ⟨V,hV,_⟩ := hbanks.1.entry hn
  obtain ⟨_,i,_,_,_,_,c,X₀,N₀,_,_,_,_,τ,X',hnl',hni,hP',hR',hπ',hY₀,hc,h₀,hQ',hZ',hσ',hY₁,hτ,hX',hbank⟩ :=
    hbanks.2 n V hV
  obtain rfl := hnl.unique hnl'
  obtain rfl := h.carriers.single hP hP'
  obtain rfl := h.orders.single hR hR'
  obtain rfl := h.maps.single hπ hπ'
  obtain rfl := hF.single hY hY₀
  obtain rfl := h.carriers.single hQ hQ'
  obtain rfl := h.orders.single hZ hZ'
  obtain rfl := h.maps.single hσ hσ'
  obtain rfl := hF.single hY' hY₁
  obtain ⟨j,_,hlj,_⟩ := h.cuts.2 l hlw
  obtain ⟨τ',hτ',pr,_⟩ := hi.next n l i P R Q Z hnl hni hP hR hQ hZ
  have eq : τ = τ' := by
    have f : functionOn τ Q := ⟨P,hτ.1⟩
    have f' : functionOn τ' Q := ⟨P,hτ'.1⟩
    apply f.ext f'
    intro x hx y
    obtain ⟨u,hu,_⟩ := f.entry hx
    obtain ⟨v,hv,_⟩ := f'.entry hx
    obtain rfl := (hτ.2 _ _ hu).unique (hhist l j Q hlj hQ x hx) (hτ'.2 _ _ hv)
    constructor
    · intro hy
      obtain rfl := f.single hu hy
      exact hv
    · intro hy
      obtain rfl := f'.single hv hy
      exact hu
  subst τ'
  have p := h.atCut n i P R π hni hP hR hπ
  have q := h.atCut l j Q Z σ hlj hQ hZ hσ
  have ho := ht.order h hF hP hR hc
  obtain ⟨e,he,_⟩ := ht.1.entry hlw
  obtain ⟨hz,X,N,h₁⟩ := ht.2 l Q Z σ Y' e hQ hZ hσ hY' he
  have old := (groundPrefixWords.iff ho p.projection hl).mp h₀
  have family := (groundPrefixWords.iff hz q.projection hl).mp h₁
  have hnU := hwU n hn
  have hlU := hwU l hlw
  have jfn : functionOn J w := ⟨δ,h.cuts⟩
  have adv := hadv n l i j P R Q Z τ hn hnl hni hlj hP hR hQ hZ
    (hU.1 J n i hJU hnU hni w jfn) (hU.1 J l j hJU hlU hlj w jfn)
    (hU.1 A n P hAU hnU hP w h.carriers) (hU.1 A l Q hAU hlU hQ w h.carriers) hτ pr
  exact ⟨τ,c,e,X₀,X,N₀,N,X',V,M₀,ho,hz,p.projection,q.projection,pr,
    p.restrict.compose_functions q.restrict hτ hist,adv,old,family,hX',hM,
    hM.graph_value hGM hV,hU.1 G n V hGU hnU hV w hbanks.1,hbank,
    hcapt n l P R c Q X' hn hlw hnU hlU hP hR hc hQ hX' ho, hread n P R c hn hnU hP hR hc ho⟩

end Michael.Internal
