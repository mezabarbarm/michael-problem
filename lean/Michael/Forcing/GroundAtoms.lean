module

public import Michael.Forcing.GroundSyntax
public import Michael.Forcing.InternalFilter

/-!
# The local equations of atomic forcing in the ground language

Smaller conditions are stronger. Membership requires a dense set
of witnesses below the given condition. Equality requires the two
inclusions, each of which tests the membership of a child below all
common refinements. A pair of internal relation tables is used on
a single set of names closed under children.

The realization lemmas hold in arbitrary structures. Existence and
uniqueness of solutions to the recursion in ZFC are separate obligations.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}

/-- A preorder of conditions with greatest element t. -/
def forcingOrder (P R t : M) : Prop :=
  ((∀ x : M, ((belongs x P) → (graphAt R x x))) ∧ ((∀ x : M, (∀ y : M, ((graphAt R x y) → ((belongs x
    P) ∧ (belongs y P))))) ∧ ((∀ x : M, (∀ y : M, (∀ z : M, ((graphAt R x y) → ((graphAt R y z) →
    (graphAt R x z)))))) ∧ ((belongs t P) ∧ (∀ x : M, ((belongs x P) → (graphAt R x t)))))))

def forcingOrderF (P R t : Fin n) : Code n :=
  ((allQ (impQ (belongsF (Fin.last n) P.castSucc) (graphAtF R.castSucc (Fin.last n) (Fin.last n)))) ⊓
    ((allQ (allQ (impQ (graphAtF R.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)))
    ((belongsF (Fin.last n).castSucc P.castSucc.castSucc) ⊓ (belongsF (Fin.last (n + 1))
    P.castSucc.castSucc))))) ⊓ ((allQ (allQ (allQ (impQ (graphAtF R.castSucc.castSucc.castSucc
    (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc) (impQ (graphAtF
    R.castSucc.castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 1 + 1))) (graphAtF
    R.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 1 + 1)))))))) ⊓
    ((belongsF t P) ⊓ (allQ (impQ (belongsF (Fin.last n) P.castSucc) (graphAtF R.castSucc (Fin.last n)
    t.castSucc)))))))

theorem realize_forcingOrder (P R t : Fin n) (a : Empty → M) (v : Fin n → M) :
    (forcingOrderF P R t).Realize a v ↔ forcingOrder (v P) (v R) (v t) := by
  simp only [forcingOrderF, forcingOrder, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_belongs, realize_graphAt, allQ, impQ, Fin.snoc_last,
    Fin.snoc_castSucc]

/-- The triple consisting of a condition and two names belongs to A. -/
def atomLookup (A p x y : M) : Prop :=
  (∃ z : M, ((pairCode z x y) ∧ (graphAt A p z)))

def atomLookupF (A p x y : Fin n) : Code n :=
  (exQ ((pairCodeF (Fin.last n) x.castSucc y.castSucc) ⊓ (graphAtF A.castSucc p.castSucc (Fin.last
    n))))

theorem realize_atomLookup (A p x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (atomLookupF A p x y).Realize a v ↔ atomLookup (v A) (v p) (v x) (v y) := by
  simp only [atomLookupF, atomLookup, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_graphAt, realize_pairCode, exQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- Some strengthening v is below the weight s and forces equality with the child z. -/
def memWitness (P R E q x y : M) : Prop :=
  (∃ v : M, ((belongs v P) ∧ ((graphAt R v q) ∧ (∃ s : M, ((belongs s P) ∧ ((graphAt R v s) ∧ (∃ z : M,
    ((graphAt y z s) ∧ (atomLookup E v x z)))))))))

def memWitnessF (P R E q x y : Fin n) : Code n :=
  (exQ ((belongsF (Fin.last n) P.castSucc) ⊓ ((graphAtF R.castSucc (Fin.last n) q.castSucc) ⊓ (exQ
    ((belongsF (Fin.last (n + 1)) P.castSucc.castSucc) ⊓ ((graphAtF R.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n + 1))) ⊓ (exQ ((graphAtF y.castSucc.castSucc.castSucc (Fin.last (n + 1 +
    1)) (Fin.last (n + 1)).castSucc) ⊓ (atomLookupF E.castSucc.castSucc.castSucc (Fin.last
    n).castSucc.castSucc x.castSucc.castSucc.castSucc (Fin.last (n + 1 + 1)))))))))))

theorem realize_memWitness (P R E q x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (memWitnessF P R E q x y).Realize a v ↔ memWitness (v P) (v R) (v E) (v q) (v x) (v y) := by
  simp only [memWitnessF, memWitness, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_atomLookup, realize_belongs, realize_graphAt, exQ, Fin.snoc_last, Fin.snoc_castSucc]

def memEquation (P R E p x y : M) : Prop :=
  (∀ q : M, ((belongs q P) → ((graphAt R q p) → (memWitness P R E q x y))))

def memEquationF (P R E p x y : Fin n) : Code n :=
  (allQ (impQ (belongsF (Fin.last n) P.castSucc) (impQ (graphAtF R.castSucc (Fin.last n) p.castSucc)
    (memWitnessF P.castSucc R.castSucc E.castSucc (Fin.last n) x.castSucc y.castSucc))))

theorem realize_memEquation (P R E p x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (memEquationF P R E p x y).Realize a v ↔ memEquation (v P) (v R) (v E) (v p) (v x) (v y) := by
  simp only [memEquationF, memEquation, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_belongs, realize_graphAt, realize_memWitness, allQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- Every entry in x forces membership of its child in y below p and the entry condition. -/
def subEquation (P R N p x y : M) : Prop :=
  (∀ z : M, (∀ s : M, ((belongs s P) → ((graphAt x z s) → (∀ q : M, ((belongs q P) → ((graphAt R q p) →
    ((graphAt R q s) → (atomLookup N q z y)))))))))

def subEquationF (P R N p x y : Fin n) : Code n :=
  (allQ (allQ (impQ (belongsF (Fin.last (n + 1)) P.castSucc.castSucc) (impQ (graphAtF
    x.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))) (allQ (impQ (belongsF (Fin.last (n +
    1 + 1)) P.castSucc.castSucc.castSucc) (impQ (graphAtF R.castSucc.castSucc.castSucc (Fin.last (n + 1
    + 1)) p.castSucc.castSucc.castSucc) (impQ (graphAtF R.castSucc.castSucc.castSucc (Fin.last (n + 1 +
    1)) (Fin.last (n + 1)).castSucc) (atomLookupF N.castSucc.castSucc.castSucc (Fin.last (n + 1 + 1))
    (Fin.last n).castSucc.castSucc y.castSucc.castSucc.castSucc)))))))))

theorem realize_subEquation (P R N p x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (subEquationF P R N p x y).Realize a v ↔ subEquation (v P) (v R) (v N) (v p) (v x) (v y) := by
  simp only [subEquationF, subEquation, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_atomLookup, realize_belongs, realize_graphAt, allQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

def eqEquation (P R N p x y : M) : Prop :=
  ((subEquation P R N p x y) ∧ (subEquation P R N p y x))

def eqEquationF (P R N p x y : Fin n) : Code n :=
  ((subEquationF P R N p x y) ⊓ (subEquationF P R N p y x))

theorem realize_eqEquation (P R N p x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (eqEquationF P R N p x y).Realize a v ↔ eqEquation (v P) (v R) (v N) (v p) (v x) (v y) := by
  simp only [eqEquationF, eqEquation, BoundedFormula.realize_inf, realize_subEquation]

/-- The tables E and N satisfy both recursion equations at every argument in the pool. -/
def atomicTables (P R U E N : M) : Prop :=
  ((namePool U P) ∧ (∀ p : M, ((belongs p P) → (∀ x : M, ((belongs x U) → (∀ y : M, ((belongs y U) →
    (((atomLookup E p x y) ↔ (eqEquation P R N p x y)) ∧ ((atomLookup N p x y) ↔ (memEquation P R E p x
    y))))))))))

def atomicTablesF (P R U E N : Fin n) : Code n :=
  ((namePoolF U P) ⊓ (allQ (impQ (belongsF (Fin.last n) P.castSucc) (allQ (impQ (belongsF (Fin.last (n
    + 1)) U.castSucc.castSucc) (allQ (impQ (belongsF (Fin.last (n + 1 + 1))
    U.castSucc.castSucc.castSucc) ((iffQ (atomLookupF E.castSucc.castSucc.castSucc (Fin.last
    n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 1 + 1))) (eqEquationF
    P.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc N.castSucc.castSucc.castSucc (Fin.last
    n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 1 + 1)))) ⊓ (iffQ (atomLookupF
    N.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last
    (n + 1 + 1))) (memEquationF P.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc
    E.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last
    (n + 1 + 1))))))))))))

theorem realize_atomicTables (P R U E N : Fin n) (a : Empty → M) (v : Fin n → M) :
    (atomicTablesF P R U E N).Realize a v ↔ atomicTables (v P) (v R) (v U) (v E) (v N) := by
  simp only [atomicTablesF, atomicTables, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_atomLookup, realize_belongs,
    realize_eqEquation, realize_memEquation, realize_namePool, allQ, impQ, iffQ, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundForceEq (P R p x y : M) : Prop :=
  ((belongs p P) ∧ (∃ U : M, (∃ E : M, (∃ N : M, ((belongs x U) ∧ ((belongs y U) ∧ ((atomicTables P R U
    E N) ∧ (atomLookup E p x y))))))))

def groundForceEqF (P R p x y : Fin n) : Code n :=
  ((belongsF p P) ⊓ (exQ (exQ (exQ ((belongsF x.castSucc.castSucc.castSucc (Fin.last
    n).castSucc.castSucc) ⊓ ((belongsF y.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc) ⊓
    ((atomicTablesF P.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc (Fin.last
    n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 1 + 1))) ⊓ (atomLookupF (Fin.last
    (n + 1)).castSucc p.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc
    y.castSucc.castSucc.castSucc))))))))

theorem realize_groundForceEq (P R p x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundForceEqF P R p x y).Realize a v ↔ groundForceEq (v P) (v R) (v p) (v x) (v y) := by
  simp only [groundForceEqF, groundForceEq, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_atomLookup, realize_atomicTables, realize_belongs, exQ, Fin.snoc_last, Fin.snoc_castSucc]

def groundForceMem (P R p x y : M) : Prop :=
  ((belongs p P) ∧ (∃ U : M, (∃ E : M, (∃ N : M, ((belongs x U) ∧ ((belongs y U) ∧ ((atomicTables P R U
    E N) ∧ (atomLookup N p x y))))))))

def groundForceMemF (P R p x y : Fin n) : Code n :=
  ((belongsF p P) ⊓ (exQ (exQ (exQ ((belongsF x.castSucc.castSucc.castSucc (Fin.last
    n).castSucc.castSucc) ⊓ ((belongsF y.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc) ⊓
    ((atomicTablesF P.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc (Fin.last
    n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 1 + 1))) ⊓ (atomLookupF (Fin.last
    (n + 1 + 1)) p.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc
    y.castSucc.castSucc.castSucc))))))))

theorem realize_groundForceMem (P R p x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundForceMemF P R p x y).Realize a v ↔ groundForceMem (v P) (v R) (v p) (v x) (v y) := by
  simp only [groundForceMemF, groundForceMem, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_atomLookup, realize_atomicTables, realize_belongs, exQ, Fin.snoc_last, Fin.snoc_castSucc]

variable {P R t U E N p q x y : M}

theorem forcingOrder.preorder (h : forcingOrder P R t) : preorderOn P R :=
  ⟨h.1,h.2.1,h.2.2.1⟩

theorem memEquation.strengthen (h : memEquation P R E p x y)
    (ho : preorderOn P R) (hq : graphAt R q p) : memEquation P R E q x y :=
  fun v hv hvq => h v hv (ho.2.2 v q p hvq hq)

theorem subEquation.strengthen (h : subEquation P R N p x y)
    (ho : preorderOn P R) (hq : graphAt R q p) : subEquation P R N q x y :=
  fun z s hs hzs v hv hvq => h z s hs hzs v hv (ho.2.2 v q p hvq hq)

theorem eqEquation.strengthen (h : eqEquation P R N p x y)
    (ho : preorderOn P R) (hq : graphAt R q p) : eqEquation P R N q x y :=
  ⟨h.1.strengthen ho hq,h.2.strengthen ho hq⟩

theorem groundForceEq.strengthen (h : groundForceEq P R p x y)
    (ho : preorderOn P R) (hq : graphAt R q p) : groundForceEq P R q x y := by
  obtain ⟨hp,U,E,N,hx,hy,ht,he⟩ := h
  have hq' := (ho.2.1 q p hq).1
  have hr := (ht.2 p hp x hx y hy).1.mp he
  exact ⟨hq',U,E,N,hx,hy,ht,(ht.2 q hq' x hx y hy).1.mpr (hr.strengthen ho hq)⟩

theorem groundForceMem.strengthen (h : groundForceMem P R p x y)
    (ho : preorderOn P R) (hq : graphAt R q p) : groundForceMem P R q x y := by
  obtain ⟨hp,U,E,N,hx,hy,ht,he⟩ := h
  have hq' := (ho.2.1 q p hq).1
  have hr := (ht.2 p hp x hx y hy).2.mp he
  exact ⟨hq',U,E,N,hx,hy,ht,(ht.2 q hq' x hx y hy).2.mpr (hr.strengthen ho hq)⟩

theorem groundForceEq.symm (h : groundForceEq P R p x y) : groundForceEq P R p y x := by
  obtain ⟨hp,U,E,N,hx,hy,ht,he⟩ := h
  have hr := (ht.2 p hp x hx y hy).1.mp he
  exact ⟨hp,U,E,N,hy,hx,ht,(ht.2 p hp y hy x hx).1.mpr ⟨hr.2,hr.1⟩⟩

end Michael.Internal
