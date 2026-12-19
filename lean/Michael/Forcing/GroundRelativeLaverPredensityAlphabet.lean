module

public import Michael.Forcing.GroundRelativeLaverPredensityRowHull
public import Michael.Forcing.GroundClosedDecisions

/-!
# Closing the countable set under all letters and prefix projections

Finiteness of the possibilities for each old row is sufficient to put
every letter in U, even when the full alphabet and condition set are
uncountable. This does not assert that interpretations are ground words.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

theorem groundFiniteRows.hull (h : groundFiniteRows L b w B W) (hw : omegaSet w)
    (ha : isSubset B A) (hwa : isSubset w A) :
    groundClosedSets w A (fun U => isSubset w U ∧
      ∀ i, belongs i w → ∀ r v, groundDecision L b B W i r v → belongs v U) := by
  have hc := groundClosedSets.indexed hw w A
    (allQ (allQ (impQ (groundDecisionF 0 1 2 3 4 6 7) (belongsF 7 5)))) ![L,b,B,W]
    (fun i U => ∀ r v, groundDecision L b B W i r v → belongs v U)
    (by
      intro _ _
      simp only [allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
        realize_groundDecision,realize_belongs]
      rfl)
    (by
      intro i hi
      obtain ⟨D,hD,_⟩ := ground_possibilities L b B W i
      obtain ⟨m,hm,hd⟩ := h i hi D hD
      have hdw := hd.trans (embeds.subset (hw.transitive _ hm))
      have hda : isSubset D A := by
        intro y hy
        obtain ⟨q,hq⟩ := (hD y).mp hy
        exact ha _ hq.2.1
      exact (groundClosedSets.members hw hdw hda).imp
        (fun U _ _ hU r v hr => hU _ ((hD v).mpr ⟨r,hr⟩)))
  exact ((groundClosedSets.members hw (embeds.refl w) hwa).and hw hc).imp
    (fun U _ _ hu => ⟨hu.1,fun i hi => hu.2 i hi (hu.1 _ hi)⟩)

theorem groundClosedSets.projected (hw : omegaSet w) (hπ : functionGraph π S Q)
    (ha : isSubset Q A) :
    groundClosedSets w A (fun U => ∀ x y, belongs x U → graphAt π x y → belongs y U) := by
  have hf : functionOn π S := ⟨Q,hπ⟩
  have hc := groundClosedSets.binary hw A (graphAtF 0 1 3) ![π]
    (fun x _ y => graphAt π x y)
    (by intro _ _ _; simp only [groundStep,realize_graphAt]; rfl)
    (fun _ _ _ _ h h' => hf.single h h')
  apply hc.imp
  intro U _ _ h x y hx hxy
  exact h x hx x hx y (ha y (hπ.value (hf.domain hxy) hxy)) hxy

end Michael.Internal
