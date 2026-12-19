module

public import Michael.Model.GroundSumSeparation
public import Michael.Forcing.GroundHistoryParameters

/-! # One operation witnesses master extensions at all relevant successors -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {T C κ K w W I H Z t D V A : M}

theorem groundSumIteration.simultaneous (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (ha : groundHistoryParameters κ C w D V A) :
    groundClosedSets w A (fun U => ∀ i, belongs i κ → belongs i U → groundLayerAdvance T C w i U) := by
  apply groundClosedSets.indexed hs.omega κ A (groundLayerAdvanceF 0 1 2 3 4) ![T,C,w]
    (groundLayerAdvance T C w) (fun _ _ => realize_groundLayerAdvance _ _ _ _ _ _ _)
  intro i hi
  obtain ⟨j,hj⟩ := ground_successor i
  have hκ := hs.second.cardinal.1
  have hti := (hκ.member hi).1
  have hij : isSubset i j := fun _ e => (hj _).mpr (.inl e)
  have hjD := ha.successor hκ hi hj
  have hjκ : isSubset j κ := by
    rcases (ha.cuts j).mp hjD with e|rfl
    · exact hκ.1 _ e
    · exact fun _ e => e
  obtain ⟨P,R,_,hP,hR,_,_⟩ := h.1.order hs.alphabet (hκ.1 _ hi) hti
  obtain ⟨S,L,_,hS,hL,_,_⟩ := h.1.order hs.alphabet hjκ (hj.ordinal (hκ.member hi)).1
  obtain ⟨π,hπ,hu⟩ := ground_history_projection hS hP hij
  have hb := ha.parameters ((ha.cuts i).mpr (.inl hi)) hP R
  have hsA : isSubset S A := fun _ e => ha.point _ (ha.stage hjD hS _ e)
  apply (h.advance hs hi hj hP hR hS hL hπ hb hsA).imp
  intro U _ _ had j' hj' P' R' hp S' L' hs π' hπ'
  obtain rfl := hj.unique hj'
  obtain ⟨rfl,rfl⟩ := (show groundLayer T C w i P R from ⟨hP,hR⟩).unique hp
  obtain ⟨rfl,rfl⟩ := (show groundLayer T C w j S L from ⟨hS,hL⟩).unique hs
  obtain rfl := hu _ hπ'
  exact had

end Michael.Internal
