module

public import Michael.Forcing.GroundRelativeLaverPredensityHulls

/-! # Old dense tests for all new dense subsets in the paired hull

The carrier in the quotient need not have any new label. In contrast,
the quotient may have new dense sets. An old code J gives a total
dense test: hit a marked upper bound or rule out every such hit.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π T K σ τ w E A D p q s r a d F J x y : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z B Y ρ U X : hg.Extension ho.preorder}

def groundFactorMark (R L π J r y : M) : Prop :=
  graphAt L r y ∧ ∃ c, graphAt π r c ∧ ∃ d, graphAt J y d ∧ graphAt R c d

def groundFactorMarkF {n : ℕ} (R L π J r y : Fin n) : Code n :=
  groundReindex (graphAtF 1 4 5 ⊓ exQ (graphAtF 2 4 6 ⊓
    exQ (graphAtF 3 5 7 ⊓ graphAtF 0 6 7))) ![R,L,π,J,r,y]

omit [M ⊨ ZFC.theory] in
theorem realize_groundFactorMark {n : ℕ} (R L π J r y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFactorMarkF R L π J r y).Realize e v ↔
      groundFactorMark (v R) (v L) (v π) (v J) (v r) (v y) := by
  simp only [groundFactorMarkF,groundFactorMark,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
  rfl

def groundFactorTries (R L π J r : M) : Prop :=
  (∃ y, groundFactorMark R L π J r y) ∨ ¬ ∃ s y, graphAt L s r ∧ groundFactorMark R L π J s y

def groundFactorTriesF {n : ℕ} (R L π J r : Fin n) : Code n :=
  groundReindex (exQ (groundFactorMarkF 0 1 2 3 4 5) ⊔
    notQ (exQ (exQ (graphAtF 1 5 4 ⊓ groundFactorMarkF 0 1 2 3 5 6)))) ![R,L,π,J,r]

omit [M ⊨ ZFC.theory] in
theorem realize_groundFactorTries {n : ℕ} (R L π J r : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFactorTriesF R L π J r).Realize e v ↔ groundFactorTries (v R) (v L) (v π) (v J) (v r) := by
  simp only [groundFactorTriesF,groundFactorTries,realize_groundReindex,exQ,notQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,BoundedFormula.realize_not,
    BoundedFormula.realize_sup,realize_graphAt,realize_groundFactorMark]
  rfl

def groundFactorTests (R S L π E : M) : Prop :=
  ∀ J, belongs J E →
    (∃ D, belongs D E ∧ ∀ r, belongs r D ↔ belongs r S ∧ groundFactorTries R L π J r) ∧
    ∀ r, belongs r E → (∃ y, groundFactorMark R L π J r y) →
      ∃ y, belongs y E ∧ groundFactorMark R L π J r y

def groundFactorTestsF {n : ℕ} (R S L π E : Fin n) : Code n :=
  groundReindex (allQ (impQ (belongsF 5 4)
    (exQ (belongsF 6 4 ⊓ allQ (iffQ (belongsF 7 6) (belongsF 7 1 ⊓ groundFactorTriesF 0 2 3 5 7))) ⊓
     allQ (impQ (belongsF 6 4) (impQ (exQ (groundFactorMarkF 0 2 3 5 6 7))
       (exQ (belongsF 7 4 ⊓ groundFactorMarkF 0 2 3 5 6 7))))))) ![R,S,L,π,E]

omit [M ⊨ ZFC.theory] in
theorem realize_groundFactorTests {n : ℕ} (R S L π E : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFactorTestsF R S L π E).Realize e v ↔ groundFactorTests (v R) (v S) (v L) (v π) (v E) := by
  simp only [groundFactorTestsF,groundFactorTests,realize_groundReindex,exQ,allQ,impQ,iffQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,BoundedFormula.realize_imp,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,realize_graphAt,realize_belongs,
    realize_groundFactorTries,realize_groundFactorMark]
  rfl

theorem groundClosedSets.factor_tests (hw : omegaSet w) (R π : M)
    (hl : preorderOn S L) (ha : isSubset S A) (hb : ∀ D, isSubset D S → belongs D A) :
    groundClosedSets w A (groundFactorTests R S L π) := by
  have h₁ := groundClosedSets.binary hw A
    (allQ (iffQ (belongsF 7 6) (belongsF 7 1 ⊓ groundFactorTriesF 0 2 3 4 7))) ![R,S,L,π]
    (fun J _ D => ∀ r, belongs r D ↔ belongs r S ∧ groundFactorTries R L π J r)
    (by
      intro _ _ _
      simp only [groundStep,allQ,iffQ,BoundedFormula.realize_all,BoundedFormula.realize_iff,
        BoundedFormula.realize_inf,realize_belongs,realize_groundFactorTries]
      rfl)
    (fun _ _ _ _ e e' => extensionality fun y => (e y).trans (e' y).symm)
  have h₂ := groundClosedSets.choose hw A (groundFactorMarkF 0 1 2 3 4 5) ![R,L,π]
    (groundFactorMark R L π) (fun _ _ _ => realize_groundFactorMark _ _ _ _ _ _ _ _)
  apply (h₁.and hw h₂).imp
  rintro U _ _ ⟨c₁,c₂⟩ J hJ
  obtain ⟨D,hD⟩ := ground_separate S (groundFactorTriesF 0 1 2 3 4) ![R,L,π,J]
  simp only [realize_groundFactorTries] at hD
  change ∀ r, belongs r D ↔ belongs r S ∧ groundFactorTries R L π J r at hD
  refine ⟨⟨D,c₁ J hJ J hJ D (hb D (fun _ e => ((hD _).mp e).1)) hD,hD⟩,?_⟩
  rintro r hr ⟨y,hy⟩
  exact c₂ J hJ r hr ⟨y,ha y (hl.2.1 _ _ hy.1).2,hy⟩

end Michael.Internal
