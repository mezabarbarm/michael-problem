module

public import Michael.Forcing.GroundRelativeLaverLimitMaster

/-!
# Advancing a single master on a proper subinterval

The old cut i, the new cut j and the final ordinal γ lie in U. Only
groundClimb for i to j is used, never the conclusion at γ. For every old
dense set D this constructs a new supported master with the exact old
restriction. It selects conditions of D which refine the previous
decision. An optional thinning of the request is allowed and must keep
its projected predensity. No assertion of such thinning for Laver names
is implicit.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K U γ S L i j p V D : M}

namespace groundLaverLimitStage

variable (h : groundLaverLimitStage T C w U S L i p V)
  (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ)
  (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L)
  (hi : belongs i γ) (hj : belongs j γ) (hij : isSubset i j)
  (hju : belongs j U) (hγu : belongs γ U) (hcl : groundClimb T C w U i j)
  (hd : belongs D U) (hD : groundDense S L D)
include h hm hγ hγκ hS hi hj hij hju hγu hcl hd hD

theorem advance_with {test : M → Prop}
    (hthin : ∀ P R π Y, groundLayer T C w i P R → groundHistoryProjection π S P i →
      belongs Y U → groundNextRequest R L π V D Y → groundProjectedPredense R π Y p →
      ∃ B, belongs B U ∧ isSubset B Y ∧ groundProjectedPredense R π B p ∧
        ∀ y, belongs y B → test y) :
    ∃ q Z, groundLaverLimitStage T C w U S L j q Z ∧ groundRestriction p q i ∧
      (∀ a y, graphAt Z a y → belongs y D ∧ test y) ∧
      ∀ I A, functionOn A I → graphAt A i V → graphAt A j Z → groundLaverLimitLink T S L A i j q := by
  obtain ⟨P,R,π,W,hP,hπ,hp,hmp,hW,hpre,hthread⟩ := h.witness
  have hoi := hγ.member hi
  have hoj := hγ.member hj
  have hjγ := hγ.1 j hj
  have hiκ : isSubset i κ := fun x hx => hγκ _ (hγ.1 i hi x hx)
  have hjκ : isSubset j κ := fun x hx => hγκ _ (hjγ x hx)
  have hr := hm.order hoi hiκ hP
  have hl := hm.order hγ hγκ hS
  have hpr := hm.restrict hoi hγκ (hγ.1 i hi) hP hS hπ
  obtain ⟨Y,hY,hn⟩ := hthread.2.2 D hd hD
  have he := hn.predense hr hpr hl hthread.1 hD hpre
  obtain ⟨B,hB,hBY,hpred,hgood⟩ := hthin P R π Y hP hπ hY hn he
  have hbD : isSubset B D := fun y hy => ((hn y).mp (hBY _ hy)).1
  have hbS : isSubset B S := fun y hy => hD.1 y (hbD y hy)
  obtain ⟨Q,R',hQ⟩ := hm.layer hoj hjκ
  obtain ⟨σ,hσ,_⟩ := ground_history_projection hS.1 hQ.1 hjγ
  obtain ⟨q,hq,hpq,hs,hqM,hqpred⟩ := hm.climb_via hoj hγ hγκ hij hjγ hju hγu
    hcl hP hQ hS hπ hσ hp h.supported hmp hB hbS hpred
  obtain ⟨Z,_,hZ⟩ := (hm.closed j γ hoj hγ hγκ hju hγu hjγ Q R' hQ S L hS σ hσ B hB hbS).2
  refine ⟨q,Z,⟨hs,Q,R',σ,B,hQ,hσ,hq,hqM,hbS,hqpred,hZ⟩,hpq,?_,?_⟩
  · intro a y hay
    have hy := (hZ.1.entry hay).2
    exact ⟨hbD _ hy,hgood _ hy⟩
  · intro I A hA hv hz
    exact hn.limit_link hS hπ hσ hQ hP hr hij hA hv hz hthread.1 hZ.1 hBY

/-- Meeting an old dense set and keeping all earlier decisions takes
no additional thinning hypothesis. -/
theorem advance :
    ∃ q Z, groundLaverLimitStage T C w U S L j q Z ∧ groundRestriction p q i ∧
      (∀ a y, graphAt Z a y → belongs y D) ∧
      ∀ I A, functionOn A I → graphAt A i V → graphAt A j Z → groundLaverLimitLink T S L A i j q := by
  obtain ⟨q,Z,hq,hpq,hZ,hlink⟩ := h.advance_with hm hγ hγκ hS hi hj hij hju hγu hcl hd hD
    (test := fun _ => True) (fun _ _ _ Y _ _ hY _ hpred =>
      ⟨Y,hY,fun _ e => e,hpred,fun _ _ => trivial⟩)
  exact ⟨q,Z,hq,hpq,fun a y e => (hZ a y e).1,hlink⟩

end groundLaverLimitStage
end Michael.Internal
