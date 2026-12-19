module

public import Michael.Forcing.GroundRelativeLaverPredensityBankPick

/-!
# Uniform closure under reading names across all orders in one hull

The admissible orders and target alphabets are not required to form a
countable family. The four parameters may themselves be recovered by
evaluation of an old function on cuts belonging to the chosen hull.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


variable {c X : M}

def groundWordScope (w A P R c X U : M) : Prop :=
  groundParameters P R A → isSubset X A → forcingOrder P R c →
    ∀ f, belongs f U → groundWordCaptureAt P R c w X f U

def groundWordScopeF {n : ℕ} (w A P R c X U : Fin n) : Code n :=
  groundReindex (impQ (groundParametersF 2 3 1) (impQ (isSubsetF 5 1)
    (impQ (forcingOrderF 2 3 4) (allQ (impQ (belongsF 7 6)
      (groundWordCaptureAtF 2 3 4 0 5 7 6)))))) ![w,A,P,R,c,X,U]

theorem realize_groundWordScope {n : ℕ} (w A P R c X U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundWordScopeF w A P R c X U).Realize a v ↔
      groundWordScope (v w) (v A) (v P) (v R) (v c) (v X) (v U) := by
  simp only [groundWordScopeF,groundWordScope,realize_groundReindex,impQ,allQ,
    BoundedFormula.realize_imp,BoundedFormula.realize_all,realize_groundParameters,realize_isSubset,
    realize_forcingOrder,realize_belongs,realize_groundWordCaptureAt]
  rfl

def groundWordScopes (w A U : M) : Prop :=
  ∀ P, belongs P U → ∀ R, belongs R U → ∀ c, belongs c U → ∀ X, belongs X U →
    groundWordScope w A P R c X U

theorem groundClosedSets.word_scopes [Countable M] (hw : omegaSet w) (A : M) :
    groundClosedSets w A (groundWordScopes w A) := by
  let φ : Code 4 := allQ (impQ (belongsF 4 1) (impQ (belongsF 4 3)
    (allQ (impQ (belongsF 5 1) (impQ (belongsF 5 3)
      (allQ (impQ (belongsF 6 1) (impQ (belongsF 6 3)
        (groundWordScopeF 0 1 2 4 5 6 3)))))))))
  have all := groundClosedSets.indexed hw A A φ ![w,A]
    (fun P U => ∀ R, belongs R A → belongs R U → ∀ c, belongs c A → belongs c U →
      ∀ X, belongs X A → belongs X U → groundWordScope w A P R c X U) (by
        intro _ _
        simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
          realize_belongs,realize_groundWordScope]
        rfl) (by
      intro P hP
      let ψ : Code 5 := allQ (impQ (belongsF 5 1) (impQ (belongsF 5 4)
        (allQ (impQ (belongsF 6 1) (impQ (belongsF 6 4)
          (groundWordScopeF 0 1 2 3 5 6 4))))))
      apply groundClosedSets.indexed hw A A ψ ![w,A,P]
        (fun R U => ∀ c, belongs c A → belongs c U →
          ∀ X, belongs X A → belongs X U → groundWordScope w A P R c X U)
      · intro _ _
        simp only [ψ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
          realize_belongs,realize_groundWordScope]
        rfl
      intro R _
      apply groundClosedSets.indexed hw A A
        (allQ (impQ (belongsF 6 1) (impQ (belongsF 6 5)
          (groundWordScopeF 0 1 2 3 4 6 5)))) ![w,A,P,R]
        (fun c U => ∀ X, belongs X A → belongs X U → groundWordScope w A P R c X U)
      · intro _ _
        simp only [allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
          realize_belongs,realize_groundWordScope]
        rfl
      intro c _
      apply groundClosedSets.indexed hw A A (groundWordScopeF 0 1 2 3 4 5 6)
        ![w,A,P,R,c] (groundWordScope w A P R c)
      · exact fun _ _ => realize_groundWordScope _ _ _ _ _ _ _ _ _
      intro X _
      by_cases h : groundParameters P R A ∧ isSubset X A ∧ forcingOrder P R c
      · exact (groundClosedSets.word_capture hw h.1 h.2.2 h.2.1).imp
          (fun _ _ _ hv _ _ _ => hv)
      · exact (groundClosedSets.constant hw hP).imp
          (fun _ _ _ _ hp hx ho => (h ⟨hp,hx,ho⟩).elim))
  exact all.imp (fun _ hu _ h P hp R hr c hc X hx =>
    h P (hu _ hp) hp R (hu _ hr) hr c (hu _ hc) hc X (hu _ hx) hx)

end Michael.Internal
