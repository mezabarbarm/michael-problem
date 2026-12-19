module

public import Michael.Forcing.GroundRelativeLaverPredensityTransfer

/-!
# Dense tests for a single row

A decision table need not be downward closed. We therefore require an
extension of a condition that carries the desired decision, not that
the extension itself be entered in the table. The dense set may also
fail to be open. The list containing the chosen value need not be in U.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {D x n v E Y : M}

/-- y extends an actual row decision; we do not change the given table. -/
def groundRowBelow (L b B W n y v : M) : Prop :=
  ∃ t, graphAt L y t ∧ groundDecision L b B W n t v

def groundRowBelowF {k : ℕ} (L b B W n y v : Fin k) : Code k :=
  exQ (graphAtF L.castSucc y.castSucc (Fin.last k) ⊓
    groundDecisionF L.castSucc b.castSucc B.castSucc W.castSucc n.castSucc (Fin.last k) v.castSucc)

theorem realize_groundRowBelow {k : ℕ} (L b B W n y v : Fin k) (a : Empty → M) (u : Fin k → M) :
    (groundRowBelowF L b B W n y v).Realize a u ↔
      groundRowBelow (u L) (u b) (u B) (u W) (u n) (u y) (u v) := by
  simp only [groundRowBelowF,groundRowBelow,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_groundDecision,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRowHull (S L b B W U : M) : Prop :=
  ∀ D, belongs D U → isSubset D S → ∀ n, belongs n U → ∀ v, belongs v U →
    ∀ x, belongs x U → ∃ Y, belongs Y U ∧ ∀ y, belongs y Y ↔
      belongs y D ∧ graphAt L y x ∧ groundRowBelow L b B W n y v

theorem groundClosedSets.row_hull (hw : omegaSet w) (S L b B W : M)
    (ha : ∀ D, isSubset D S → belongs D A) :
    groundClosedSets w A (groundRowHull S L b B W) := by
  have h₁ := groundClosedSets.binary hw A
    (allQ (iffQ (belongsF 8 7) (belongsF 8 0 ⊓ groundRowBelowF 1 2 3 4 5 8 6))) ![S,L,b,B,W]
    (fun n v E => ∀ y, belongs y E ↔ belongs y S ∧ groundRowBelow L b B W n y v)
    (by
      intro _ _ _
      simp only [groundStep,allQ,iffQ,BoundedFormula.realize_all,BoundedFormula.realize_iff,
        BoundedFormula.realize_inf,realize_belongs,realize_groundRowBelow]
      rfl)
    (fun _ _ _ _ e e' => extensionality fun y => (e y).trans (e' y).symm)
  have h₂ := groundClosedSets.binary hw A (intersectionSetF 2 0 1) (default : Fin 0 → M)
    (fun D E F => intersectionSet F D E) (fun _ _ _ => realize_intersectionSet _ _ _ _ _)
    (fun _ _ _ _ e e' => extensionality fun y => (e y).trans (e' y).symm)
  have h₃ := groundClosedSets.binary hw A
    (allQ (iffQ (belongsF 4 3) (belongsF 4 1 ⊓ graphAtF 0 4 2))) ![L]
    (fun F x Y => ∀ y, belongs y Y ↔ belongs y F ∧ graphAt L y x)
    (by
      intro _ _ _
      simp only [groundStep,allQ,iffQ,BoundedFormula.realize_all,BoundedFormula.realize_iff,
        BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
      rfl)
    (fun _ _ _ _ e e' => extensionality fun y => (e y).trans (e' y).symm)
  apply (h₁.and hw (h₂.and hw h₃)).imp
  rintro U _ _ ⟨c₁,c₂,c₃⟩ D hdu hd n hnu v hvu x hxu
  obtain ⟨E,hE⟩ := ground_separate S (groundRowBelowF 0 1 2 3 4 6 5) ![L,b,B,W,n,v]
  simp only [realize_groundRowBelow] at hE
  have he : ∀ y, belongs y E ↔ belongs y S ∧ groundRowBelow L b B W n y v := hE
  have heu := c₁ n hnu v hvu E (ha E (fun y hy => ((he y).mp hy).1)) he
  obtain ⟨F,hF⟩ := ground_separate D (belongsF 1 0) ![E]
  simp only [realize_belongs] at hF
  have hf : intersectionSet F D E := hF
  have hfs : isSubset F S := fun y hy => hd _ ((hf y).mp hy).1
  have hfu := c₂ D hdu E heu F (ha F hfs) hf
  obtain ⟨Y,hY⟩ := ground_separate F (graphAtF 0 2 1) ![L,x]
  simp only [realize_graphAt] at hY
  have hy : ∀ y, belongs y Y ↔ belongs y F ∧ graphAt L y x := hY
  refine ⟨Y,c₃ F hfu x hxu Y (ha Y (fun y e => hfs _ ((hy y).mp e).1)) hy,fun y => ?_⟩
  rw [hy y,hf y,he y]
  exact ⟨fun e => ⟨e.1.1,e.2,e.1.2.2⟩,fun e => ⟨⟨e.1,hd y e.1,e.2.2⟩,e.2.1⟩⟩

end Michael.Internal
