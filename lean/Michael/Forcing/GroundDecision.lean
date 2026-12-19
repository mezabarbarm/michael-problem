module

public import Michael.Forcing.GroundOrdinalSquare
public import Michael.Forcing.GroundMixing
public import Michael.Forcing.GroundRegularGraphs

/-!
# Ground decision tables and the two preservation criteria

For an input x, the table W records condition-value pairs (q,y).
Deciding conditions are dense, and compatible decisions agree.
All conditions, values, tables and witnesses to smallness belong to
the prescribed ground. No external counting is involved.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R p A B W K w x q r y z : M}

def groundDecision (R p B W x q y : M) : Prop :=
  graphAt R q p ∧ belongs y B ∧ atomLookup W q x y

def groundDecisionF (R p B W x q y : Fin n) : Code n :=
  graphAtF R q p ⊓ (belongsF y B ⊓ atomLookupF W q x y)

theorem realize_groundDecision (R p B W x q y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDecisionF R p B W x q y).Realize a v ↔
      groundDecision (v R) (v p) (v B) (v W) (v x) (v q) (v y) := by
  simp only [groundDecisionF,groundDecision,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs,realize_atomLookup]

def groundDecisionRow (R p B W x : M) : Prop :=
  (∀ q y r z, groundDecision R p B W x q y → groundDecision R p B W x r z →
    groundCompatible R q r → y = z) ∧
  ∀ q, graphAt R q p → ∃ r y, graphAt R r q ∧ groundDecision R p B W x r y

def groundDecisionRowF (R p B W x : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let q := (Fin.last n).castSucc.castSucc.castSucc
  let y := (Fin.last (n+1)).castSucc.castSucc
  let r := (Fin.last (n+2)).castSucc
  let z := Fin.last (n+3)
  let d := groundDecisionF (l R) (l p) (l B) (l W) (l x)
  let m := fun k : Fin n => k.castSucc.castSucc.castSucc
  allQ (allQ (allQ (allQ (impQ (d q y) (impQ (d r z)
    (impQ (groundCompatibleF (l R) q r) (sameF y z))))))) ⊓
  allQ (impQ (graphAtF R.castSucc (Fin.last n) p.castSucc)
    (exQ (exQ (graphAtF (m R) (Fin.last (n+1)).castSucc (Fin.last n).castSucc.castSucc ⊓
      groundDecisionF (m R) (m p) (m B) (m W) (m x) (Fin.last (n+1)).castSucc (Fin.last (n+2))))))

theorem realize_groundDecisionRow (R p B W x : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDecisionRowF R p B W x).Realize a v ↔
      groundDecisionRow (v R) (v p) (v B) (v W) (v x) := by
  simp only [groundDecisionRowF,groundDecisionRow,allQ,exQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,realize_graphAt,realize_same,realize_groundCompatible,
    realize_groundDecision,Fin.snoc_castSucc,Fin.snoc_last]

def groundDecisionTable (R p A B W : M) : Prop :=
  ∀ x, belongs x A → groundDecisionRow R p B W x

def groundDecisionTableF (R p A B W : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) A.castSucc)
    (groundDecisionRowF R.castSucc p.castSucc B.castSucc W.castSucc (Fin.last n)))

theorem realize_groundDecisionTable (R p A B W : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDecisionTableF R p A B W).Realize a v ↔
      groundDecisionTable (v R) (v p) (v A) (v B) (v W) := by
  simp only [groundDecisionTableF,groundDecisionTable,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_groundDecisionRow,
    Fin.snoc_castSucc,Fin.snoc_last]

def groundDecisionOnto (R p A B W : M) : Prop :=
  ∀ y, belongs y B → ∀ q, graphAt R q p →
    ∃ x r, belongs x A ∧ graphAt R r q ∧ groundDecision R p B W x r y

def groundAntichain (P R D : M) : Prop :=
  isSubset D P ∧ ∀ q, belongs q D → ∀ r, belongs r D → groundCompatible R q r → q = r

def groundAntichainF (P R D : Fin n) : Code n :=
  let q := (Fin.last n).castSucc
  let r := Fin.last (n+1)
  isSubsetF D P ⊓ allQ (impQ (belongsF (Fin.last n) D.castSucc)
    (allQ (impQ (belongsF r D.castSucc.castSucc)
      (impQ (groundCompatibleF R.castSucc.castSucc q r) (sameF q r)))))

theorem realize_groundAntichain (P R D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundAntichainF P R D).Realize a v ↔ groundAntichain (v P) (v R) (v D) := by
  simp only [groundAntichainF,groundAntichain,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_isSubset,
    realize_same,realize_groundCompatible,Fin.snoc_castSucc,Fin.snoc_last]

/-- The bound K means the successor of |K| satisfies the chain condition. -/
def groundChainBound (P R K : M) : Prop :=
  ∀ D, groundAntichain P R D → embeds D K

def groundChainBoundF (P R K : Fin n) : Code n :=
  allQ (impQ (groundAntichainF P.castSucc R.castSucc (Fin.last n))
    (embedsF (Fin.last n) K.castSucc))

theorem realize_groundChainBound (P R K : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundChainBoundF P R K).Realize a v ↔ groundChainBound (v P) (v R) (v K) := by
  simp only [groundChainBoundF,groundChainBound,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_groundAntichain,realize_embeds,Fin.snoc_castSucc,Fin.snoc_last]

def groundCaptured (R q A B W D : M) : Prop :=
  ∀ x, belongs x A → ∀ r y, groundDecision R q B W x r y → belongs y D

def groundCapturedF (R q A B W D : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let x := (Fin.last n).castSucc.castSucc
  let r := (Fin.last (n+1)).castSucc
  let y := Fin.last (n+2)
  allQ (impQ (belongsF (Fin.last n) A.castSucc)
    (allQ (allQ (impQ (groundDecisionF (l R) (l q) (l B) (l W) x r y) (belongsF y (l D))))))

theorem realize_groundCaptured (R q A B W D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCapturedF R q A B W D).Realize a v ↔
      groundCaptured (v R) (v q) (v A) (v B) (v W) (v D) := by
  simp only [groundCapturedF,groundCaptured,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_groundDecision,Fin.snoc_castSucc,Fin.snoc_last]

/-- Countable capture is only required here for countable ordinals A
and possible values below the first uncountable ordinal K. -/
def groundCountableCapture (P R w K : M) : Prop :=
  ∀ p, belongs p P → ∀ A, belongs A K → ∀ W, groundDecisionTable R p A K W →
    ∃ q D, graphAt R q p ∧ embeds D w ∧ groundCaptured R q A K W D

def groundCountableCaptureF (P R w K : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc
  let p := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let A := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let W := (Fin.last (n+2)).castSucc.castSucc
  let q := (Fin.last (n+3)).castSucc
  let D := Fin.last (n+4)
  let f := fun k : Fin n => k.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) P.castSucc)
    (allQ (impQ (belongsF (Fin.last (n+1)) K.castSucc.castSucc)
      (allQ (impQ (groundDecisionTableF (f R) (Fin.last n).castSucc.castSucc
        (Fin.last (n+1)).castSucc (f K) (Fin.last (n+2)))
        (exQ (exQ (graphAtF (l R) q p ⊓ (embedsF D (l w) ⊓
          groundCapturedF (l R) q A (l K) W D)))))))))

theorem realize_groundCountableCapture (P R w K : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCountableCaptureF P R w K).Realize a v ↔
      groundCountableCapture (v P) (v R) (v w) (v K) := by
  simp only [groundCountableCaptureF,groundCountableCapture,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_embeds,realize_groundDecisionTable,
    realize_graphAt,realize_groundCaptured,Fin.snoc_castSucc,Fin.snoc_last]

end Michael.Internal
