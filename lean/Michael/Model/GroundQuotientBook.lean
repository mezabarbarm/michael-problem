module

public import Michael.Model.GroundQuotientSupportCut

/-! # An old table of charts, for a fixed base cut -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C κ K P R γ w δ I W : M}

def groundTailLayerCode (T C w γ P β z : M) : Prop :=
  ∃ S L π u, groundLayer T C w β S L ∧ groundHistoryProjection π S P γ ∧
    pairCode u L π ∧ pairCode z S u

private def tailLayerCodeF : Code 7 :=
  exQ (exQ (exQ (exQ
    (groundLayerF 0 1 2 5 7 8 ⊓ (groundHistoryProjectionF 9 7 4 3 ⊓
      (pairCodeF 10 8 9 ⊓ pairCodeF 6 7 10))))))

private theorem realize_tailLayerCode (v : Fin 7 → M) :
    tailLayerCodeF.Realize default v ↔
      groundTailLayerCode (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  simp only [tailLayerCodeF, groundTailLayerCode, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLayer, realize_groundHistoryProjection, realize_pairCode]
  rfl

theorem ground_tail_book
    (hs : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hγ : groundLayer T C w γ P R)
    (hδ : ordinalSet δ) (hδκ : isSubset δ κ) :
    ∃ D F, (∀ β, belongs β D ↔ isSubset β δ ∧ ordinalSet β ∧ isSubset γ β) ∧
      functionOn F D ∧
      ∀ β, belongs β D → ∀ z,
        graphAt F β z ↔ groundTailLayerCode T C w γ P β z := by
  obtain ⟨J,hJ⟩ := ground_successor δ
  obtain ⟨D,hD⟩ := ground_separate J (isSubsetF 0 1) ![γ]
  have hdom (β : M) : belongs β D ↔ isSubset β δ ∧ ordinalSet β ∧ isSubset γ β := by
    rw [hD,realize_isSubset]
    change belongs β J ∧ isSubset γ β ↔ _
    constructor
    · rintro ⟨hb,hγβ⟩
      have hbo := (hJ.ordinal hδ).member hb
      have hβd : isSubset β δ := by
        rcases (hJ β).mp hb with h | rfl
        · exact hδ.1 β h
        · exact fun _ e => e
      exact ⟨hβd,hbo,hγβ⟩
    · rintro ⟨hβd,hbo,hγβ⟩
      refine ⟨(hJ β).mpr ?_,hγβ⟩
      rcases ground_ordinal_compare hbo hδ with hb | rfl | hb
      · exact .inl hb
      · exact .inr rfl
      · exact (ground_not_self δ (hβd δ hb)).elim
  obtain ⟨A,F,hF,hrel⟩ := ground_function D tailLayerCodeF ![T,C,w,γ,P] (by
    intro β hβ
    have ⟨hβδ,hβo,hγβ⟩ := (hdom β).mp hβ
    obtain ⟨S,L,b,hS,hL,_,_⟩ := ht.order hs.alphabet
      (fun i hi => hδκ i (hβδ i hi)) hβo.1
    obtain ⟨π,hπ,huniq⟩ := ground_history_projection hS hγ.1 hγβ
    obtain ⟨u,hu⟩ := pairCode_exists L π
    obtain ⟨z,hz⟩ := pairCode_exists S u
    refine ⟨z,(realize_tailLayerCode _).mpr ⟨S,L,π,u,⟨hS,hL⟩,hπ,hu,hz⟩,?_⟩
    intro z' h'
    obtain ⟨S',L',π',u',h',hπ',hu',hz'⟩ := (realize_tailLayerCode _).mp h'
    obtain ⟨rfl,rfl⟩ := h'.unique ⟨hS,hL⟩
    obtain rfl := huniq π' hπ'
    obtain rfl := hu'.unique hu
    exact hz'.unique hz)
  refine ⟨D,F,hdom,⟨A,hF.1⟩,?_⟩
  intro β hβ z
  exact (hrel β hβ z).trans (realize_tailLayerCode _)

end Michael.Internal
