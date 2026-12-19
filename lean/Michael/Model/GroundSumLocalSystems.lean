module

public import Michael.Model.GroundSumSystems
public import Michael.Forcing.GroundRelativeLaverPredensityDense

/-! # Simultaneous tagged master extensions at all successors -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R b S L π T C κ K w W I i j H Z t B : M}

variable {D V A : M}

theorem groundSumIteration.tagged_advance (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hi : belongs i κ) (hj : isSuccessor i j)
    (hP : groundHistories P i C w) (hR : groundHistoryOrder R P T i)
    (hS : groundHistories S j C w) (hL : groundHistoryOrder L S T j)
    (hπ : groundHistoryProjection π S P i)
    (hb : groundParameters P R B) (hsB : isSubset S B)
    (hsb : ∀ X, isSubset X S → belongs X B) :
    groundClosedSets w B (groundLocalAdvance P R S L π) := by
  obtain ⟨P',R',b,F,hf⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hi
  obtain rfl : P' = P := extensionality fun x => (hf.histories x).trans (hP x).symm
  obtain rfl : R' = R := extensionality fun x => (hf.relation x).trans (hR x).symm
  obtain ⟨U,Q,Y,m,A,e,g,_,hg,hA,hstep,hstage⟩ := h.stage hi hf
  have hκ := hs.second.cardinal.1
  have ht := (hκ.member hi).1
  have hij : isSubset i j := fun _ h => (hj _).mpr (.inl h)
  have hjκ : isSubset j κ := by
    intro a ha
    rcases (hj a).mp ha with ha|rfl
    · exact hκ.1 i hi _ ha
    · exact hi
  have hjt := (hj.ordinal (hκ.member hi)).1
  obtain ⟨d,hd,_⟩ := ground_blank j
  have hl := h.1.isOrder hs.alphabet hjκ hjκ hjt hS hL hd
  have hp := hπ.projection hs.omega hs.alphabet h.1 hjκ hij ht hS hP hL hR
  obtain ⟨V,hv⟩ := hstage.two_step hs.omega ht hj hs.alphabet.1 hA h.1.1 hg
    hP hR hS hL hf.order.preorder hl.preorder hπ hp
  exact hv.local_advance hf.order hs.omega hb hsB hsb (fun _ hg =>
    hg.sum_step_proper hf.order hstage.1 hstep hs.omega)

theorem groundSumIteration.tagged_successors (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (ha : groundHistoryParameters κ C w D V A) :
    groundClosedSets w A (fun U => ∀ i, belongs i κ → belongs i U → groundLocalAdjacent T C w i U) := by
  apply groundClosedSets.indexed hs.omega κ A (groundLocalAdjacentF 0 1 2 3 4) ![T,C,w]
    (groundLocalAdjacent T C w) (fun _ _ => realize_groundLocalAdjacent _ _ _ _ _ _ _)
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
  apply (h.tagged_advance hs hi hj hP hR hS hL hπ hb hsA
    (fun X hx => ha.sets X (fun x hy => ha.stage hjD hS x (hx _ hy)))).imp
  intro U _ _ had j' hj' P' R' hp S' L' hs π' hπ'
  obtain rfl := hj.unique hj'
  obtain ⟨rfl,rfl⟩ := (show groundLayer T C w i P R from ⟨hP,hR⟩).unique hp
  obtain ⟨rfl,rfl⟩ := (show groundLayer T C w j S L from ⟨hS,hL⟩).unique hs
  obtain rfl := hu _ hπ'
  exact had


/-- Each extra closure (tagged steps, restriction and singleton) is
arranged before the hull is chosen. The same hull works at every cut. -/
theorem groundSumIteration.local_systems (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (ha : groundHistoryParameters κ C w D V A) :
    groundClosedSets w A (groundLocalMasterSystem T C w κ K) := by
  have hw := hs.omega
  have cr := groundClosedSets.binary hw A
    (exQ (functionOnF 0 3) ⊓ groundRestrictionF 2 0 1) (default : Fin 0 → M)
    (fun x i y => (∃ j, functionOn x j) ∧ groundRestriction y x i)
    (by
      intro _ _ _
      simp only [groundStep,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_functionOn,realize_groundRestriction]
      rfl)
    (fun _ _ _ _ e e' => e.2.unique e.1.choose_spec e'.2)
  have cs := groundClosedSets.label_singletons hw A
  apply ((h.systems hs ha).and hw ((h.tagged_successors hs ha).and hw (cr.and hw cs))).imp
  rintro U _ _ ⟨hm,had,hr,hsing⟩
  refine ⟨hm,had,?_,?_⟩
  · intro i j hi hiκ hiu x y hx hxu hy
    have hyv := (ha.stages y).mpr ⟨i,(ha.cut_iff hm.ordinal hi).mpr hiκ,hy.history hx⟩
    exact hr x hxu i hiu y (ha.point _ hyv) ⟨⟨j,hx.1.1⟩,hy⟩
  · intro j hj hjκ x hx hxu
    obtain ⟨X,hX⟩ := doubleton_exists x x
    have hsing' := singleton_iff.mpr hX
    have hxv := (ha.stages x).mpr ⟨j,(ha.cut_iff hm.ordinal hj).mpr hjκ,hx⟩
    have hsub : isSubset X V := fun z hz => ((hsing' z).mp hz).symm ▸ hxv
    exact ⟨X,hsing x hxu X (ha.sets X hsub) hsing',hsing'⟩

end Michael.Internal
