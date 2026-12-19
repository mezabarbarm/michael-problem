module

public import Michael.Model.GroundTailChartWords

/-! # Coordinating the tops used in the name tables and the later hull

A preorder can have several top codes. Take a single internal map
of tops that actually witness the chosen checked-word assertions. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w γ δ S L J A D E b B W F T : M}

def groundChartTops (w L b B W A D E F T : M) : Prop :=
  functionOn T w ∧ ∀ n P R π Y c, graphAt A n P → graphAt D n R → graphAt E n π →
    graphAt F n Y → graphAt T n c → forcingOrder P R c ∧
      ∃ X N, groundPrefixWords P R c π w L b B W X N Y

theorem groundChartWords.tops (hwd : groundChartWords w S L b B W A D E F)
    (h : GroundTailCharts w γ δ S L J A D E) (hF : functionOn F w) :
    ∃ T, groundChartTops w L b B W A D E F T := by
  let φ : Code 11 := exQ <| exQ <| exQ <| exQ <| exQ <| exQ <|
    graphAtF 5 9 11 ⊓ (graphAtF 6 9 12 ⊓ (graphAtF 7 9 13 ⊓ (graphAtF 8 9 14 ⊓
      (forcingOrderF 11 12 10 ⊓ groundPrefixWordsF 11 12 10 13 0 1 2 3 4 15 16 14))))
  let v : Fin 9 → M := ![w,L,b,B,W,A,D,E,F]
  have eq (n c : M) : φ.Realize default (Fin.snoc (Fin.snoc v n) c) ↔
      ∃ P R π Y X N, graphAt A n P ∧ graphAt D n R ∧ graphAt E n π ∧ graphAt F n Y ∧
        forcingOrder P R c ∧ groundPrefixWords P R c π w L b B W X N Y := by
    simp only [φ,v,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
      realize_forcingOrder,realize_groundPrefixWords]
    rfl
  obtain ⟨T,hT,he⟩ := ground_uniformize w φ v (by
    intro n hn
    obtain ⟨Y,hY,_⟩ := hF.entry hn
    obtain ⟨P,R,π,c,X,N,hP,hR,hπ,ho,hW⟩ := (hwd n Y hY).1
    exact ⟨c,(eq n c).mpr ⟨P,R,π,Y,X,N,hP,hR,hπ,hY,ho,hW⟩⟩)
  refine ⟨T,hT,?_⟩
  intro n P R π Y c hP hR hπ hY hc
  obtain ⟨_,_,_,_,X,N,hP',hR',hπ',hY',ho,hW⟩ := (eq n c).mp (he n c hc)
  obtain rfl := h.carriers.single hP hP'
  obtain rfl := h.orders.single hR hR'
  obtain rfl := h.maps.single hπ hπ'
  obtain rfl := hF.single hY hY'
  exact ⟨ho,X,N,hW⟩

theorem groundChartTops.order (ht : groundChartTops w L b B W A D E F T)
    (h : GroundTailCharts w γ δ S L J A D E) (hF : functionOn F w)
    {n P R c : M} (hP : graphAt A n P) (hR : graphAt D n R) (hc : graphAt T n c) :
    forcingOrder P R c := by
  have hn := ht.1.domain hc
  obtain ⟨π,hπ,_⟩ := h.maps.entry hn
  obtain ⟨Y,hY,_⟩ := hF.entry hn
  exact (ht.2 n P R π Y c hP hR hπ hY hc).1

end Michael.Internal
