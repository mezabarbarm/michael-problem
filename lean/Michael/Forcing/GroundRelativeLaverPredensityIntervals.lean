module

public import Michael.Forcing.GroundRelativeLaverPredensityTransfer

/-!
# First-order statements for the tagged extension property

The relation of requests is quantified over all sets in the model;
only the values, not the relation itself, have to lie in the hull.
All induction on cuts will use internal separation and foundation.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {T C w κ K U i j k P R S L Q Z π σ τ p q W : M}


def groundLocalRequestF (R S π U p F : Fin n) : Code n := groundReindex
  (allQ (allQ (impQ (graphAtF 5 6 7) (belongsF 7 3 ⊓ (belongsF 7 1 ⊓
    exQ (graphAtF 2 7 8 ⊓ graphAtF 0 6 8))))) ⊓
   allQ (impQ (graphAtF 0 6 4) (exQ (exQ (graphAtF 0 7 6 ⊓ graphAtF 5 7 8)))))
  ![R,S,π,U,p,F]

theorem realize_groundLocalRequest (R S π U p F : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLocalRequestF R S π U p F).Realize e v ↔
      groundLocalRequest (v R) (v S) (v π) (v U) (v p) (v F) := by
  simp only [groundLocalRequestF,realize_groundReindex,groundLocalRequest,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
  rfl

def groundLocalAdvanceF (P R S L π U : Fin n) : Code n := groundReindex
  (allQ (impQ (belongsF 6 0) (impQ (groundMasterOnF 0 1 5 6)
    (allQ (impQ (groundLocalRequestF 1 2 4 5 6 7)
      (exQ (graphAtF 4 8 6 ⊓ (groundMasterOnF 2 3 5 8 ⊓
       allQ (impQ (graphAtF 3 9 8) (exQ (exQ (exQ (exQ
        (graphAtF 3 10 9 ⊓ (graphAtF 4 10 11 ⊓ (graphAtF 1 11 12 ⊓
          (graphAtF 7 12 13 ⊓ graphAtF 3 10 13)))))))))))))))))
  ![P,R,S,L,π,U]

theorem realize_groundLocalAdvance (P R S L π U : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLocalAdvanceF P R S L π U).Realize e v ↔
      groundLocalAdvance (v P) (v R) (v S) (v L) (v π) (v U) := by
  simp only [groundLocalAdvanceF,realize_groundReindex,groundLocalAdvance,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundMasterOn,
    realize_groundLocalRequest]
  rfl

def groundLocalInterval (T C w U i j : M) : Prop :=
  ∀ P R, groundLayer T C w i P R → ∀ S L, groundLayer T C w j S L →
    ∀ π, groundHistoryProjection π S P i → groundLocalAdvance P R S L π U

def groundLocalIntervalF (T C w U i j : Fin n) : Code n := groundReindex
  (allQ (allQ (impQ (groundLayerF 0 1 2 4 6 7)
    (allQ (allQ (impQ (groundLayerF 0 1 2 5 8 9)
      (allQ (impQ (groundHistoryProjectionF 10 8 6 4)
        (groundLocalAdvanceF 6 7 8 9 10 3)))))))))
  ![T,C,w,U,i,j]

theorem realize_groundLocalInterval (T C w U i j : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLocalIntervalF T C w U i j).Realize e v ↔
      groundLocalInterval (v T) (v C) (v w) (v U) (v i) (v j) := by
  simp only [groundLocalIntervalF,realize_groundReindex,groundLocalInterval,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_groundLayer,
    realize_groundHistoryProjection,realize_groundLocalAdvance]
  rfl

def groundLocalIntervalTo (T C w U j : M) : Prop :=
  ∀ i, ordinalSet i → isSubset i j → belongs i U → groundLocalInterval T C w U i j

def groundLocalIntervalToF (T C w U j : Fin n) : Code n := groundReindex
  (allQ (impQ (ordinalSetF 5) (impQ (isSubsetF 5 4)
    (impQ (belongsF 5 3) (groundLocalIntervalF 0 1 2 3 5 4))))) ![T,C,w,U,j]

theorem realize_groundLocalIntervalTo (T C w U j : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLocalIntervalToF T C w U j).Realize e v ↔
      groundLocalIntervalTo (v T) (v C) (v w) (v U) (v j) := by
  simp only [groundLocalIntervalToF,realize_groundReindex,groundLocalIntervalTo,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_ordinalSet,
    realize_isSubset,realize_belongs,realize_groundLocalInterval]
  rfl


def groundLocalAdjacent (T C w i U : M) : Prop :=
  ∀ j, isSuccessor i j → groundLocalInterval T C w U i j

def groundLocalAdjacentF (T C w i U : Fin n) : Code n := groundReindex
  (allQ (impQ (isSuccessorF 3 5) (groundLocalIntervalF 0 1 2 4 3 5))) ![T,C,w,i,U]

theorem realize_groundLocalAdjacent (T C w i U : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLocalAdjacentF T C w i U).Realize e v ↔
      groundLocalAdjacent (v T) (v C) (v w) (v i) (v U) := by
  simp only [groundLocalAdjacentF,realize_groundReindex,groundLocalAdjacent,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_isSuccessor,
    realize_groundLocalInterval]
  rfl

end Michael.Internal
