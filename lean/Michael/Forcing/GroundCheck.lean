module

public import Michael.Forcing.GroundFormulaStep
public import Michael.Forcing.GroundTransitive

/-!
# Every object of the ground model has a checked name

The induction predicate below is a formula of the membership language.
All recursive diagrams, their domains and their ranges belong to the
given structure, with no external foundation requirement.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {P t : M}

theorem checkedName_exists (ht : belongs t P) (x : M) : ∃ y, checkedName P t x y := by
  let φ : Code 3 := exQ (checkedNameF 0 1 2 3)
  have hφ (z : M) : φ.Realize default (Fin.snoc ![P,t] z) ↔ ∃ y, checkedName P t z y := by
    simp only [φ, exQ, BoundedFormula.realize_ex, realize_checkedName]
    rfl
  apply (hφ x).mp
  refine ground_set_induction φ ![P,t] ?_ x
  intro z ih
  exact (hφ z).mpr (checkedName_step ht (fun w hw => (hφ w).mp (ih w hw)))

theorem checkedName_existsUnique (ht : belongs t P) (x : M) : ∃! y, checkedName P t x y := by
  obtain ⟨y,hy⟩ := checkedName_exists ht x
  exact ⟨y,hy,fun _ hz => hz.unique hy⟩

end Michael.Internal
