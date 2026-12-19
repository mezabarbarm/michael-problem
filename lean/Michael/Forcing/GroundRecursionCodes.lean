module

public import Michael.Forcing.GroundOrdinalRecursion

/-! # Formula for bounded recursive solutions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n m : ℕ}

def groundSolutionF (φ : Code (n+3)) (b : Fin n → Fin m) (A B f : Fin m) : Code m :=
  let i := (Fin.last m).castSucc
  let y := Fin.last (m+1)
  let g := Fin.last (m+2)
  let b' := fun k => (b k).castSucc.castSucc.castSucc
  functionGraphF f A B ⊓ allQ (allQ (impQ (graphAtF f.castSucc.castSucc i y)
    (exQ (functionGraphF g i.castSucc B.castSucc.castSucc.castSucc ⊓
      (isSubsetF g f.castSucc.castSucc.castSucc ⊓
        groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b' i.castSucc) g) y.castSucc))))))

theorem realize_groundSolution (φ : Code (n+3)) (b : Fin n → Fin m)
    (A B f : Fin m) (a : Empty → M) (v : Fin m → M) :
    (groundSolutionF φ b A B f).Realize a v ↔
      groundSolution (v A) (v B) φ (v ∘ b) (v f) := by
  simp only [groundSolutionF,groundSolution,groundStep,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_graphAt,realize_functionGraph,realize_isSubset,
    realize_groundReindex,Fin.comp_snoc,Fin.snoc_last,Fin.snoc_castSucc]
  have ha : a = default := Subsingleton.elim _ _
  subst a
  simp only [Function.comp_def,Fin.snoc_castSucc]

end Michael.Internal
