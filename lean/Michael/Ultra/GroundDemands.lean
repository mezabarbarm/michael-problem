module

public import Michael.Ultra.GroundCross

/-!
# Internal demands for adjoining selector tests and cells

A rule is a pair (S,f). With f empty it records the cell S. With f
a monotone bound it imposes the window test on the words picked by S.
A solution permits multiple designated words for one request. Only
the existence of a word and the treatment of all extras are needed.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundSelectorTest (S f q N e : M) : Prop :=
  ∀ m D, pairCode e m D → ∀ t, belongs t D → graphAt S e t → groundWindow m t f q N

def groundSelectorTestF (S f q N e : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let m := (Fin.last n).castSucc
  let D := Fin.last (n+1)
  let t := Fin.last (n+2)
  allQ (allQ (impQ (pairCodeF e.castSucc.castSucc m D)
    (allQ (impQ (belongsF t D.castSucc) (impQ (graphAtF (l S) (l e) t)
      (groundWindowF m.castSucc t (l f) (l q) (l N)))))))

theorem realize_groundSelectorTest (S f q N e : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSelectorTestF S f q N e).Realize a v ↔
      groundSelectorTest (v S) (v f) (v q) (v N) (v e) := by
  simp only [groundSelectorTestF,groundSelectorTest,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_pairCode,realize_graphAt,realize_groundWindow,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraAccept (w r q N e : M) : Prop :=
  ∀ S f, pairCode r S f → (isEmptySet f → belongs e S) ∧
    (groundMonPlus w f → groundSelectorTest S f q N e)

def groundUltraAcceptF (w r q N e : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let S := (Fin.last n).castSucc
  let f := Fin.last (n+1)
  allQ (allQ (impQ (pairCodeF (l r) S f) ((impQ (isEmptySetF f) (belongsF (l e) S)) ⊓
    impQ (groundMonPlusF (l w) f) (groundSelectorTestF S f (l q) (l N) (l e)))))

theorem realize_groundUltraAccept (w r q N e : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraAcceptF w r q N e).Realize a v ↔
      groundUltraAccept (v w) (v r) (v q) (v N) (v e) := by
  simp only [groundUltraAcceptF,groundUltraAccept,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_pairCode,realize_isEmptySet,
    realize_belongs,realize_groundMonPlus,realize_groundSelectorTest,Fin.snoc_last,Fin.snoc_castSucc]

def groundDesignated (t g l : M) : Prop :=
  groundUltraAbove t g ∧ ∀ k a, belongs k l → graphAt t k a → graphAt g k a

def groundDesignatedF (t g l : Fin n) : Code n :=
  let k := (Fin.last n).castSucc
  let a := Fin.last (n+1)
  groundUltraAboveF t g ⊓ allQ (allQ (impQ (belongsF k l.castSucc.castSucc)
    (impQ (graphAtF t.castSucc.castSucc k a) (graphAtF g.castSucc.castSucc k a))))

theorem realize_groundDesignated (t g l : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDesignatedF t g l).Realize a v ↔ groundDesignated (v t) (v g) (v l) := by
  simp only [groundDesignatedF,groundDesignated,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundUltraAbove,
    realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraDemand (w A R N l q G : M) : Prop :=
  groundFinite R w ∧ isSubset R A ∧ belongs N w ∧ belongs l w ∧ groundMonPlus w q ∧
    groundFinite G w ∧ ¬ isEmptySet G ∧ ∀ g, belongs g G → groundMonPlus w g

def groundUltraDemandF (w A R N l q G : Fin n) : Code n :=
  groundFiniteF R w ⊓ (isSubsetF R A ⊓ (belongsF N w ⊓ (belongsF l w ⊓
    (groundMonPlusF w q ⊓ (groundFiniteF G w ⊓ (notQ (isEmptySetF G) ⊓
      allQ (impQ (belongsF (Fin.last n) G.castSucc) (groundMonPlusF w.castSucc (Fin.last n)))))))))

theorem realize_groundUltraDemand (w A R N l q G : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraDemandF w A R N l q G).Realize a v ↔
      groundUltraDemand (v w) (v A) (v R) (v N) (v l) (v q) (v G) := by
  simp only [groundUltraDemandF,groundUltraDemand,allQ,impQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_not,BoundedFormula.realize_inf,
    realize_groundFinite,realize_isSubset,realize_belongs,realize_groundMonPlus,realize_isEmptySet,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraSolved (Ω w b R N l q G e : M) : Prop :=
  belongs e Ω ∧ ∃ m D, pairCode e m D ∧ belongs N m ∧ belongs l m ∧
    (∀ r, belongs r R → groundUltraAccept w r q N e) ∧
    (∀ g, belongs g G → ∃ t, belongs t D ∧ groundDesignated t g l) ∧
    ∀ t, belongs t D → groundWindow m t b q N ∨ ∃ g, belongs g G ∧ groundDesignated t g l

def groundUltraSolvedF (Ω w b R N l q G e : Fin n) : Code n :=
  let z := fun k : Fin n => k.castSucc.castSucc
  let u := fun k : Fin n => (z k).castSucc
  let m := (Fin.last n).castSucc
  let D := Fin.last (n+1)
  let a := Fin.last (n+2)
  let c := Fin.last (n+3)
  let rules := allQ (impQ (belongsF a (u R)) (groundUltraAcceptF (u w) a (u q) (u N) (u e)))
  let targets := allQ (impQ (belongsF a (u G)) (exQ (belongsF c D.castSucc.castSucc ⊓
    groundDesignatedF c a.castSucc (u l).castSucc)))
  let extra := allQ (impQ (belongsF a D.castSucc)
    (groundWindowF m.castSucc a (u b) (u q) (u N) ⊔ exQ (belongsF c (u G).castSucc ⊓
      groundDesignatedF a.castSucc c (u l).castSucc)))
  belongsF e Ω ⊓ exQ (exQ (pairCodeF (z e) m D ⊓ (belongsF (z N) m ⊓
    (belongsF (z l) m ⊓ (rules ⊓ (targets ⊓ extra))))))

theorem realize_groundUltraSolved (Ω w b R N l q G e : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraSolvedF Ω w b R N l q G e).Realize a v ↔
      groundUltraSolved (v Ω) (v w) (v b) (v R) (v N) (v l) (v q) (v G) (v e) := by
  simp only [groundUltraSolvedF,groundUltraSolved,exQ,allQ,impQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    BoundedFormula.realize_sup,realize_belongs,realize_pairCode,realize_groundUltraAccept,
    realize_groundDesignated,realize_groundWindow,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraUniform (Ω w A b : M) : Prop :=
  ∀ R N l q G, groundUltraDemand w A R N l q G → ∃ e, groundUltraSolved Ω w b R N l q G e

def groundUltraUniformF (Ω w A b : Fin n) : Code n :=
  let z := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc
  let R := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let N := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let l := (Fin.last (n+2)).castSucc.castSucc
  let q := (Fin.last (n+3)).castSucc
  let G := Fin.last (n+4)
  allQ (allQ (allQ (allQ (allQ (impQ (groundUltraDemandF (z w) (z A) R N l q G)
    (exQ (groundUltraSolvedF (z Ω).castSucc (z w).castSucc (z b).castSucc R.castSucc
      N.castSucc l.castSucc q.castSucc G.castSucc (Fin.last (n+5)))))))))

theorem realize_groundUltraUniform (Ω w A b : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraUniformF Ω w A b).Realize a v ↔ groundUltraUniform (v Ω) (v w) (v A) (v b) := by
  simp only [groundUltraUniformF,groundUltraUniform,exQ,allQ,impQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_groundUltraDemand,
    realize_groundUltraSolved,Fin.snoc_last,Fin.snoc_castSucc]

end Michael.Internal
