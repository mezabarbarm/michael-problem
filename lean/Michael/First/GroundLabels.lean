module

public import Michael.Forcing.GroundSmallCodes

/-!
# Binary addresses, eventually zero rays and unbounded challenges

Labels are the internal functions from ω to ω. An injection d indexes
the finite binary sequences. A ray extends a given address by zeroes,
and its address of length n+1 controls the response to challenge n.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelSpace (w A d X : M) : Prop :=
  omegaSet w ∧ (∃ e o B, isEmptySet e ∧ isSuccessor e o ∧ doubleton B e o ∧ groundSequences A B w)
    ∧ injectiveGraph d A w ∧ groundFunctions X w w

def groundLabelSpaceF (w A d X : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  omegaSetF w ⊓ (exQ (exQ (exQ (isEmptySetF (Fin.last n).castSucc.castSucc ⊓ (isSuccessorF
    (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc ⊓ (doubletonF (Fin.last (n+2))
    (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc ⊓ groundSequencesF (l3 A) (Fin.last
    (n+2)) (l3 w)))))) ⊓ (injectiveGraphF d A w ⊓ groundFunctionsF X w w))

theorem realize_groundLabelSpace (w A d X : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelSpaceF w A d X).Realize env vec ↔ groundLabelSpace (vec w) (vec A) (vec d) (vec X)
      := by
  simp only [groundLabelSpaceF, groundLabelSpace, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_omegaSet, realize_isEmptySet, realize_isSuccessor,
    realize_doubleton, realize_groundSequences, realize_injectiveGraph, realize_groundFunctions,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelRay (r u m : M) : Prop :=
  functionOn r m ∧ isSubset u r ∧ ∀ i x, graphAt r i x → (∃ y, graphAt u i y) ∨ isEmptySet x

def groundLabelRayF (r u m : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  functionOnF r m ⊓ (isSubsetF u r ⊓ allQ (allQ (impQ (graphAtF r.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1))) ((exQ (graphAtF (l3 u) (Fin.last n).castSucc.castSucc (Fin.last
    (n+2))) ⊔ isEmptySetF (Fin.last (n+1)))))))

theorem realize_groundLabelRay (r u m : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRayF r u m).Realize env vec ↔ groundLabelRay (vec r) (vec u) (vec m) := by
  simp only [groundLabelRayF, groundLabelRay, allQ, impQ, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_ex, realize_functionOn, realize_isSubset, realize_graphAt,
    realize_isEmptySet, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelMark (d u m k : M) : Prop :=
  ∃ r, groundLabelRay r u m ∧ graphAt d r k

def groundLabelMarkF (d u m k : Fin n) : Code n :=
  exQ (groundLabelRayF (Fin.last n) u.castSucc m.castSucc ⊓ graphAtF d.castSucc (Fin.last n)
    k.castSucc)

theorem realize_groundLabelMark (d u m k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelMarkF d u m k).Realize env vec ↔ groundLabelMark (vec d) (vec u) (vec m) (vec k)
      := by
  simp only [groundLabelMarkF, groundLabelMark, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLabelRay, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelInside (v s : M) : Prop :=
  ∃ j u, graphAt v j u ∧ isSubset u s

def groundLabelInsideF (v s : Fin n) : Code n :=
  exQ (exQ (graphAtF v.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓ isSubsetF
    (Fin.last (n+1)) s.castSucc.castSucc))

theorem realize_groundLabelInside (v s : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelInsideF v s).Realize env vec ↔ groundLabelInside (vec v) (vec s) := by
  simp only [groundLabelInsideF, groundLabelInside, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_graphAt, realize_isSubset, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelApart (u t : M) : Prop :=
  ¬ isSubset u t ∧ ¬ isSubset t u

def groundLabelApartF (u t : Fin n) : Code n :=
  notQ (isSubsetF u t) ⊓ notQ (isSubsetF t u)

theorem realize_groundLabelApart (u t : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelApartF u t).Realize env vec ↔ groundLabelApart (vec u) (vec t) := by
  simp only [groundLabelApartF, groundLabelApart, notQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_isSubset]

def groundLabelIndependent (v : M) : Prop :=
  ∀ j u k t, graphAt v j u → graphAt v k t → ¬ (j = k) → groundLabelApart u t

def groundLabelIndependentF (v : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  allQ (allQ (allQ (allQ (impQ (graphAtF (l4 v) (l3 (Fin.last n)) (Fin.last
    (n+1)).castSucc.castSucc) (impQ (graphAtF (l4 v) (Fin.last (n+2)).castSucc (Fin.last (n+3)))
    (impQ (notQ (sameF (l3 (Fin.last n)) (Fin.last (n+2)).castSucc)) (groundLabelApartF (Fin.last
    (n+1)).castSucc.castSucc (Fin.last (n+3)))))))))

theorem realize_groundLabelIndependent (v : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelIndependentF v).Realize env vec ↔ groundLabelIndependent (vec v) := by
  simp only [groundLabelIndependentF, groundLabelIndependent, allQ, impQ, notQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    realize_graphAt, realize_same, realize_groundLabelApart, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelBelow (f i g j : M) : Prop :=
  ∀ x y, graphAt f i x → graphAt g j y → isSubset x y

def groundLabelBelowF (f i g j : Fin n) : Code n :=
  allQ (allQ (impQ (graphAtF f.castSucc.castSucc i.castSucc.castSucc (Fin.last n).castSucc) (impQ
    (graphAtF g.castSucc.castSucc j.castSucc.castSucc (Fin.last (n+1))) (isSubsetF (Fin.last
    n).castSucc (Fin.last (n+1))))))

theorem realize_groundLabelBelow (f i g j : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelBelowF f i g j).Realize env vec ↔ groundLabelBelow (vec f) (vec i) (vec g) (vec j)
      := by
  simp only [groundLabelBelowF, groundLabelBelow, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_graphAt, realize_isSubset, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelEscapes (x f w : M) : Prop :=
  ∀ n, belongs n w → ∃ m, belongs m w ∧ isSubset n m ∧ ¬ groundLabelBelow x m f m

def groundLabelEscapesF (x f w : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) w.castSucc) (exQ (belongsF (Fin.last (n+1))
    w.castSucc.castSucc ⊓ (isSubsetF (Fin.last n).castSucc (Fin.last (n+1)) ⊓ notQ
    (groundLabelBelowF x.castSucc.castSucc (Fin.last (n+1)) f.castSucc.castSucc (Fin.last
    (n+1)))))))

theorem realize_groundLabelEscapes (x f w : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelEscapesF x f w).Realize env vec ↔ groundLabelEscapes (vec x) (vec f) (vec w) := by
  simp only [groundLabelEscapesF, groundLabelEscapes, allQ, impQ, exQ, notQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_belongs, realize_isSubset,
    realize_groundLabelBelow, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelOutside (v d h y : M) : Prop :=
  ∀ s k, graphAt d s k → ¬ groundLabelInside v s → groundLabelBelow y k h k

def groundLabelOutsideF (v d h y : Fin n) : Code n :=
  allQ (allQ (impQ (graphAtF d.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (impQ
    (notQ (groundLabelInsideF v.castSucc.castSucc (Fin.last n).castSucc)) (groundLabelBelowF
    y.castSucc.castSucc (Fin.last (n+1)) h.castSucc.castSucc (Fin.last (n+1))))))

theorem realize_groundLabelOutside (v d h y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelOutsideF v d h y).Realize env vec ↔ groundLabelOutside (vec v) (vec d) (vec h)
      (vec y) := by
  simp only [groundLabelOutsideF, groundLabelOutside, allQ, impQ, notQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    realize_graphAt, realize_groundLabelInside, realize_groundLabelBelow, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelDemand (w d u N x y : M) : Prop :=
  ∀ n, belongs n w → isSubset N n → ∃ m k, isSuccessor n m ∧ groundLabelMark d u m k ∧ ∀ i,
    belongs i m → groundLabelBelow x i y k

def groundLabelDemandF (w d u N x y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) w.castSucc) (impQ (isSubsetF N.castSucc (Fin.last n)) (exQ
    (exQ (isSuccessorF (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc ⊓
    (groundLabelMarkF (l3 d) (l3 u) (Fin.last (n+1)).castSucc (Fin.last (n+2)) ⊓ allQ (impQ
    (belongsF (Fin.last (n+3)) (Fin.last (n+1)).castSucc.castSucc) (groundLabelBelowF (l4 x)
    (Fin.last (n+3)) (l4 y) (Fin.last (n+2)).castSucc))))))))

theorem realize_groundLabelDemand (w d u N x y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelDemandF w d u N x y).Realize env vec ↔ groundLabelDemand (vec w) (vec d) (vec u)
      (vec N) (vec x) (vec y) := by
  simp only [groundLabelDemandF, groundLabelDemand, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_isSubset, realize_isSuccessor, realize_groundLabelMark,
    realize_groundLabelBelow, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelFree (b v d p y : M) : Prop :=
  (∀ k, belongs k b → ∀ x, graphAt p k x → graphAt y k x) ∧ ∀ s k, graphAt d s k → ¬
    groundLabelInside v s → ∀ x, graphAt p k x → graphAt y k x

def groundLabelFreeF (b v d p y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) b.castSucc) (allQ (impQ (graphAtF p.castSucc.castSucc
    (Fin.last n).castSucc (Fin.last (n+1))) (graphAtF y.castSucc.castSucc (Fin.last n).castSucc
    (Fin.last (n+1)))))) ⊓ allQ (allQ (impQ (graphAtF d.castSucc.castSucc (Fin.last n).castSucc
    (Fin.last (n+1))) (impQ (notQ (groundLabelInsideF v.castSucc.castSucc (Fin.last n).castSucc))
    (allQ (impQ (graphAtF (l3 p) (Fin.last (n+1)).castSucc (Fin.last (n+2))) (graphAtF (l3 y)
    (Fin.last (n+1)).castSucc (Fin.last (n+2))))))))

theorem realize_groundLabelFree (b v d p y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelFreeF b v d p y).Realize env vec ↔ groundLabelFree (vec b) (vec v) (vec d) (vec p)
      (vec y) := by
  simp only [groundLabelFreeF, groundLabelFree, allQ, impQ, notQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    realize_belongs, realize_graphAt, realize_groundLabelInside, Fin.snoc_last, Fin.snoc_castSucc]

end Michael.Internal
