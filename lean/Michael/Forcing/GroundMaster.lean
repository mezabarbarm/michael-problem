module

public import Michael.Forcing.GroundDecisionBounds
public import Michael.Forcing.GroundClosure

/-!
# Countable masters and capture of ordinal decisions

The sets of conditions and of dense tests are themselves elements of
the ground model. No external enumeration of their members is used.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R w K E U q p D A W B x : M}

def groundDenseF (P R D : Fin n) : Code n :=
  let p := Fin.last n
  let q := Fin.last (n+1)
  isSubsetF D P ⊓ allQ (impQ (belongsF p P.castSucc)
    (exQ (belongsF q D.castSucc.castSucc ⊓ graphAtF R.castSucc.castSucc q p.castSucc)))

theorem realize_groundDense (P R D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDenseF P R D).Realize a v ↔ groundDense (v P) (v R) (v D) := by
  simp only [groundDenseF,groundDense,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_isSubset,realize_belongs,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

def groundDenseFamily (P R E : M) : Prop :=
  ∀ D, belongs D E → groundDense P R D

def groundDenseFamilyF (P R E : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) E.castSucc)
    (groundDenseF P.castSucc R.castSucc (Fin.last n)))

theorem realize_groundDenseFamily (P R E : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDenseFamilyF P R E).Realize a v ↔ groundDenseFamily (v P) (v R) (v E) := by
  simp only [groundDenseFamilyF,groundDenseFamily,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_groundDense,Fin.snoc_castSucc,Fin.snoc_last]

/-- The trace on U of every test from E is predense below q. -/
def groundMaster (R U E q : M) : Prop :=
  ∀ D, belongs D E → ∀ r, graphAt R r q →
    ∃ d, belongs d U ∧ belongs d D ∧ groundCompatible R r d

def groundMasterF (R U E q : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let D := (Fin.last n).castSucc.castSucc
  let r := (Fin.last (n+1)).castSucc
  let d := Fin.last (n+2)
  allQ (impQ (belongsF (Fin.last n) E.castSucc)
    (allQ (impQ (graphAtF R.castSucc.castSucc (Fin.last (n+1)) q.castSucc.castSucc)
      (exQ (belongsF d (l U) ⊓ (belongsF d D ⊓ groundCompatibleF (l R) r d))))))

theorem realize_groundMaster (R U E q : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundMasterF R U E q).Realize a v ↔ groundMaster (v R) (v U) (v E) (v q) := by
  simp only [groundMasterF,groundMaster,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs,realize_groundCompatible,Fin.snoc_castSucc,Fin.snoc_last]

/-- This is the part of the master argument used for preservation.
Additional tests depending on U will be needed for the chain bound. -/
def groundMasterSupply (P R w : M) : Prop :=
  ∀ p, belongs p P → ∀ E, embeds E w → groundDenseFamily P R E →
    ∃ q U, graphAt R q p ∧ embeds U w ∧ groundMaster R U E q

def groundMasterSupplyF (P R w : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let p := (Fin.last n).castSucc.castSucc.castSucc
  let E := (Fin.last (n+1)).castSucc.castSucc
  let q := (Fin.last (n+2)).castSucc
  let U := Fin.last (n+3)
  allQ (impQ (belongsF (Fin.last n) P.castSucc)
    (allQ (impQ (embedsF (Fin.last (n+1)) w.castSucc.castSucc)
      (impQ (groundDenseFamilyF P.castSucc.castSucc R.castSucc.castSucc (Fin.last (n+1)))
        (exQ (exQ (graphAtF (l R) q p ⊓ (embedsF U (l w) ⊓ groundMasterF (l R) U E q))))))))

theorem realize_groundMasterSupply (P R w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundMasterSupplyF P R w).Realize a v ↔ groundMasterSupply (v P) (v R) (v w) := by
  simp only [groundMasterSupplyF,groundMasterSupply,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs,realize_embeds,realize_groundDenseFamily,
    realize_groundMaster,Fin.snoc_castSucc,Fin.snoc_last]

end Michael.Internal
