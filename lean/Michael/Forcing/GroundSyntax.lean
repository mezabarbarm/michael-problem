module

public import Michael.Forcing.CardinalStatement

/-!
# Names in the language of an arbitrary ground structure

An element is a forcing name if it belongs to an internal set U
closed under taking the names in its entries. Each entry is an
ordered pair of a child and a condition. In a model of Foundation
the recursion follows membership through these pairs.

A checked name is represented by the graph of the checking recursion
on a transitive set containing the object. Its range supplies the set U.
All witnesses, including the graph, are elements of the structure.
No external well-foundedness of the structure is used for realization.
-/

@[expose] public section

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}

/-- Every entry points to another member of U and a condition in P. -/
def nameEntry (z U P : M) : Prop :=
  (∃ y : M, ((belongs y U) ∧ (∃ p : M, ((belongs p P) ∧ (pairCode z y p)))))

def nameEntryF (z U P : Fin n) : Code n :=
  (exQ ((belongsF (Fin.last n) U.castSucc) ⊓ (exQ ((belongsF (Fin.last (n + 1)) P.castSucc.castSucc) ⊓
    (pairCodeF z.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)))))))

theorem realize_nameEntry (z U P : Fin n) (a : Empty → M) (v : Fin n → M) :
    (nameEntryF z U P).Realize a v ↔ nameEntry (v z) (v U) (v P) := by
  simp only [nameEntryF, nameEntry, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_pairCode, exQ, Fin.snoc_last, Fin.snoc_castSucc]

def namePool (U P : M) : Prop :=
  (∀ x : M, ((belongs x U) → (∀ z : M, ((belongs z x) → (nameEntry z U P)))))

def namePoolF (U P : Fin n) : Code n :=
  (allQ (impQ (belongsF (Fin.last n) U.castSucc) (allQ (impQ (belongsF (Fin.last (n + 1)) (Fin.last
    n).castSucc) (nameEntryF (Fin.last (n + 1)) U.castSucc.castSucc P.castSucc.castSucc)))))

theorem realize_namePool (U P : Fin n) (a : Empty → M) (v : Fin n → M) :
    (namePoolF U P).Realize a v ↔ namePool (v U) (v P) := by
  simp only [namePoolF, namePool, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_belongs, realize_nameEntry, allQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- The internal predicate that x is a P-name. -/
def groundName (P x : M) : Prop :=
  (∃ U : M, ((belongs x U) ∧ (namePool U P)))

def groundNameF (P x : Fin n) : Code n :=
  (exQ ((belongsF x.castSucc (Fin.last n)) ⊓ (namePoolF (Fin.last n) P.castSucc)))

theorem realize_groundName (P x : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundNameF P x).Realize a v ↔ groundName (v P) (v x) := by
  simp only [groundNameF, groundName, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_namePool, exQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- The entry for z in x is exactly the pair of its checked value with t. -/
def checkRule (f t x y : M) : Prop :=
  (∀ p : M, ((belongs p y) ↔ (∃ z : M, ((belongs z x) ∧ (∃ u : M, ((graphAt f z u) ∧ (pairCode p u
    t)))))))

def checkRuleF (f t x y : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) y.castSucc) (exQ ((belongsF (Fin.last (n + 1))
    x.castSucc.castSucc) ⊓ (exQ ((graphAtF f.castSucc.castSucc.castSucc (Fin.last (n + 1)).castSucc
    (Fin.last (n + 1 + 1))) ⊓ (pairCodeF (Fin.last n).castSucc.castSucc (Fin.last (n + 1 + 1))
    t.castSucc.castSucc.castSucc)))))))

theorem realize_checkRule (f t x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (checkRuleF f t x y).Realize a v ↔ checkRule (v f) (v t) (v x) (v y) := by
  simp only [checkRuleF, checkRule, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs, realize_graphAt,
    realize_pairCode, allQ, exQ, iffQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- A is a transitive domain, U is the exact range and f is the recursion graph. -/
def checkDiagram (P t A U f : M) : Prop :=
  ((belongs t P) ∧ ((transitiveSet A) ∧ ((surjectiveGraph f A U) ∧ (∀ x : M, ((belongs x A) → (∀ y : M,
    ((belongs y U) → ((graphAt f x y) → (checkRule f t x y)))))))))

def checkDiagramF (P t A U f : Fin n) : Code n :=
  ((belongsF t P) ⊓ ((transitiveSetF A) ⊓ ((surjectiveGraphF f A U) ⊓ (allQ (impQ (belongsF (Fin.last
    n) A.castSucc) (allQ (impQ (belongsF (Fin.last (n + 1)) U.castSucc.castSucc) (impQ (graphAtF
    f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))) (checkRuleF f.castSucc.castSucc
    t.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)))))))))))

theorem realize_checkDiagram (P t A U f : Fin n) (a : Empty → M) (v : Fin n → M) :
    (checkDiagramF P t A U f).Realize a v ↔ checkDiagram (v P) (v t) (v A) (v U) (v f) := by
  simp only [checkDiagramF, checkDiagram, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_belongs, realize_checkRule, realize_graphAt,
    realize_surjectiveGraph, realize_transitiveSet, allQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- In an order with greatest condition t, y is the checked name for x. -/
def checkedName (P t x y : M) : Prop :=
  (∃ A : M, (∃ U : M, (∃ f : M, ((belongs x A) ∧ ((belongs y U) ∧ ((graphAt f x y) ∧ (checkDiagram P t
    A U f)))))))

def checkedNameF (P t x y : Fin n) : Code n :=
  (exQ (exQ (exQ ((belongsF x.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc) ⊓ ((belongsF
    y.castSucc.castSucc.castSucc (Fin.last (n + 1)).castSucc) ⊓ ((graphAtF (Fin.last (n + 1 + 1))
    x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc) ⊓ (checkDiagramF
    P.castSucc.castSucc.castSucc t.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last
    (n + 1)).castSucc (Fin.last (n + 1 + 1)))))))))

theorem realize_checkedName (P t x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (checkedNameF P t x y).Realize a v ↔ checkedName (v P) (v t) (v x) (v y) := by
  simp only [checkedNameF, checkedName, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_checkDiagram, realize_graphAt, exQ, Fin.snoc_last, Fin.snoc_castSucc]

theorem checkDiagram.namePool_of {P t A U f : M} (h : checkDiagram P t A U f) :
    namePool U P := by
  obtain ⟨ht,ha,⟨hf,hs⟩,hr⟩ := h
  intro y hy p hp
  obtain ⟨x,hx,hxy⟩ := hs y hy
  obtain ⟨z,hz,u,hu,he⟩ := (hr x hx y hy hxy p).mp hp
  obtain ⟨v,hv,_,hun⟩ := hf.2 z (ha x hx z hz)
  exact ⟨u,(hun u hu).symm ▸ hv,t,ht,he⟩

theorem checkedName.is_name {P t x y : M} (h : checkedName P t x y) :
    groundName P y := by
  obtain ⟨A,U,f,_,hy,_,hd⟩ := h
  exact ⟨U,hy,hd.namePool_of⟩

theorem groundName.entry {P x z : M} (h : groundName P x) (hz : belongs z x) :
    ∃ y, groundName P y ∧ ∃ p, belongs p P ∧ pairCode z y p := by
  obtain ⟨U,hx,hu⟩ := h
  obtain ⟨y,hy,p,hp,he⟩ := hu x hx z hz
  exact ⟨y,⟨U,hy,hu⟩,p,hp,he⟩

theorem checkedName.entry {P t x y p : M} (h : checkedName P t x y) (hp : belongs p y) :
    ∃ z, belongs z x ∧ ∃ u, checkedName P t z u ∧ pairCode p u t := by
  obtain ⟨A,U,f,hx,hy,hxy,hd⟩ := h
  obtain ⟨z,hz,u,hu,he⟩ := (hd.2.2.2 x hx y hy hxy p).mp hp
  have hza := hd.2.1 x hx z hz
  obtain ⟨v,hv,_,hun⟩ := hd.2.2.1.1.2 z hza
  exact ⟨z,hz,u,⟨A,U,f,hza,(hun u hu).symm ▸ hv,hu,hd⟩,he⟩

end Michael.Internal
