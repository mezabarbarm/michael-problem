module

public import Michael.Forcing.Quotient

/-!
# First-order statements of CH and the Michael-space conclusion

Every symbol below expands to equality, membership, classical logic and
quantifiers in the language of set theory. Each formula has a separate
realization lemma valid in arbitrary structures. All sets, functions,
families and covers in the realization range over elements of the model.

The Baire factor consists of graphs of self-maps of the least inductive
set. The product topology is given by rectangles with a basic cylinder
in the second coordinate. No separation condition is placed on X.

This file specifies the two sentences. It does not prove that the forcing
constructed in the paper exists or forces the second sentence.
-/

@[expose] public section

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}

/-- Membership interpreted by an arbitrary first-order structure. -/
def belongs (x y : M) : Prop :=
  Structure.RelMap (L := language) Relation.mem ![x, y]

abbrev Code (n : ℕ) := BooleanValued.SetTheory.BoundedFormula Empty n

def belongsF (i j : Fin n) : Code n :=
  BooleanValued.SetTheory.BoundedFormula.mem (.var (.inr i)) (.var (.inr j))

def sameF (i j : Fin n) : Code n :=
  .equal (.var (.inr i)) (.var (.inr j))

theorem realize_belongs (i j : Fin n) (a : Empty → M) (v : Fin n → M) :
    (belongsF i j).Realize a v ↔ belongs (v i) (v j) := by
  change Structure.RelMap (L := language) Relation.mem
    (fun k => (![Term.var (.inr i), Term.var (.inr j)] k).realize (Sum.elim a v)) ↔ _
  unfold belongs
  apply Iff.of_eq
  congr 1
  funext k
  fin_cases k <;> rfl

theorem realize_same (i j : Fin n) (a : Empty → M) (v : Fin n → M) :
    (sameF i j).Realize a v ↔ v i = v j := Iff.rfl

abbrev allQ {k : ℕ} (φ : Code (k+1)) : Code k := .all φ
abbrev exQ {k : ℕ} (φ : Code (k+1)) : Code k := φ.ex
abbrev notQ (φ : Code n) : Code n := φ.not
abbrev impQ (φ ψ : Code n) : Code n := φ.imp ψ
abbrev iffQ (φ ψ : Code n) : Code n := φ.iff ψ

def isSubset (X Y : M) : Prop :=
  (∀ z : M, ((belongs z X) → (belongs z Y)))

def isSubsetF (X Y : Fin n) : Code n :=
  (allQ (impQ (belongsF (Fin.last n) X.castSucc) (belongsF (Fin.last n) Y.castSucc)))

theorem realize_isSubset (X Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (isSubsetF X Y).Realize a v ↔ isSubset (v X) (v Y) := by
  simp only [isSubsetF, isSubset, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_belongs, allQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

def isEmptySet (A : M) : Prop :=
  (∀ x : M, (¬ (belongs x A)))

def isEmptySetF (A : Fin n) : Code n :=
  (allQ (notQ (belongsF (Fin.last n) A.castSucc)))

theorem realize_isEmptySet (A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (isEmptySetF A).Realize a v ↔ isEmptySet (v A) := by
  simp only [isEmptySetF, isEmptySet, BoundedFormula.realize_all, BoundedFormula.realize_not,
    realize_belongs, allQ, notQ, Fin.snoc_last, Fin.snoc_castSucc]

def isSuccessor (x y : M) : Prop :=
  (∀ t : M, ((belongs t y) ↔ ((belongs t x) ∨ (t = x))))

def isSuccessorF (x y : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) y.castSucc) ((belongsF (Fin.last n) x.castSucc) ⊔ (sameF (Fin.last
    n) x.castSucc))))

theorem realize_isSuccessor (x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (isSuccessorF x y).Realize a v ↔ isSuccessor (v x) (v y) := by
  simp only [isSuccessorF, isSuccessor, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_belongs, realize_same, allQ, iffQ, Fin.snoc_last,
    Fin.snoc_castSucc]

def inductiveSet (A : M) : Prop :=
  ((∃ e : M, ((belongs e A) ∧ (isEmptySet e))) ∧ (∀ x : M, ((belongs x A) → (∃ y : M, ((belongs y A) ∧
    (isSuccessor x y))))))

def inductiveSetF (A : Fin n) : Code n :=
  ((exQ ((belongsF (Fin.last n) A.castSucc) ⊓ (isEmptySetF (Fin.last n)))) ⊓ (allQ (impQ (belongsF
    (Fin.last n) A.castSucc) (exQ ((belongsF (Fin.last (n + 1)) A.castSucc.castSucc) ⊓ (isSuccessorF
    (Fin.last n).castSucc (Fin.last (n + 1))))))))

theorem realize_inductiveSet (A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (inductiveSetF A).Realize a v ↔ inductiveSet (v A) := by
  simp only [inductiveSetF, inductiveSet, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_belongs, realize_isEmptySet,
    realize_isSuccessor, allQ, exQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- The least inductive set. -/
def omegaSet (w : M) : Prop :=
  ((inductiveSet w) ∧ (∀ A : M, ((inductiveSet A) → (isSubset w A))))

def omegaSetF (w : Fin n) : Code n :=
  ((inductiveSetF w) ⊓ (allQ (impQ (inductiveSetF (Fin.last n)) (isSubsetF w.castSucc (Fin.last n)))))

theorem realize_omegaSet (w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (omegaSetF w).Realize a v ↔ omegaSet (v w) := by
  simp only [omegaSetF, omegaSet, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_inductiveSet, realize_isSubset, allQ, impQ, Fin.snoc_last,
    Fin.snoc_castSucc]

def singletonSet (A x : M) : Prop :=
  (∀ z : M, ((belongs z A) ↔ (z = x)))

def singletonSetF (A x : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) A.castSucc) (sameF (Fin.last n) x.castSucc)))

theorem realize_singletonSet (A x : Fin n) (a : Empty → M) (v : Fin n → M) :
    (singletonSetF A x).Realize a v ↔ singletonSet (v A) (v x) := by
  simp only [singletonSetF, singletonSet, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_belongs, realize_same, allQ, iffQ, Fin.snoc_last, Fin.snoc_castSucc]

def doubleton (A x y : M) : Prop :=
  (∀ z : M, ((belongs z A) ↔ ((z = x) ∨ (z = y))))

def doubletonF (A x y : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) A.castSucc) ((sameF (Fin.last n) x.castSucc) ⊔ (sameF (Fin.last n)
    y.castSucc))))

theorem realize_doubleton (A x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (doubletonF A x y).Realize a v ↔ doubleton (v A) (v x) (v y) := by
  simp only [doubletonF, doubleton, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_belongs, realize_same, allQ, iffQ, Fin.snoc_last,
    Fin.snoc_castSucc]

/-- Kuratowski ordered pair. -/
def pairCode (p x y : M) : Prop :=
  (∀ z : M, ((belongs z p) ↔ ((singletonSet z x) ∨ (doubleton z x y))))

def pairCodeF (p x y : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) p.castSucc) ((singletonSetF (Fin.last n) x.castSucc) ⊔ (doubletonF
    (Fin.last n) x.castSucc y.castSucc))))

theorem realize_pairCode (p x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (pairCodeF p x y).Realize a v ↔ pairCode (v p) (v x) (v y) := by
  simp only [pairCodeF, pairCode, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, realize_belongs, realize_doubleton, realize_singletonSet, allQ, iffQ,
    Fin.snoc_last, Fin.snoc_castSucc]

def graphAt (f x y : M) : Prop :=
  (∃ p : M, ((belongs p f) ∧ (pairCode p x y)))

def graphAtF (f x y : Fin n) : Code n :=
  (exQ ((belongsF (Fin.last n) f.castSucc) ⊓ (pairCodeF (Fin.last n) x.castSucc y.castSucc)))

theorem realize_graphAt (f x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (graphAtF f x y).Realize a v ↔ graphAt (v f) (v x) (v y) := by
  simp only [graphAtF, graphAt, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_belongs,
    realize_pairCode, exQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- The graph has no extraneous entries and exactly one value for each input. -/
def functionGraph (f X Y : M) : Prop :=
  ((∀ p : M, ((belongs p f) → (∃ x : M, ((belongs x X) ∧ (∃ y : M, ((belongs y Y) ∧ (pairCode p x
    y))))))) ∧ (∀ x : M, ((belongs x X) → (∃ y : M, ((belongs y Y) ∧ ((graphAt f x y) ∧ (∀ z : M,
    ((graphAt f x z) → (z = y)))))))))

def functionGraphF (f X Y : Fin n) : Code n :=
  ((allQ (impQ (belongsF (Fin.last n) f.castSucc) (exQ ((belongsF (Fin.last (n + 1))
    X.castSucc.castSucc) ⊓ (exQ ((belongsF (Fin.last (n + 1 + 1)) Y.castSucc.castSucc.castSucc) ⊓
    (pairCodeF (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 1 + 1)))))))))
    ⊓ (allQ (impQ (belongsF (Fin.last n) X.castSucc) (exQ ((belongsF (Fin.last (n + 1))
    Y.castSucc.castSucc) ⊓ ((graphAtF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))) ⊓
    (allQ (impQ (graphAtF f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 1
    + 1))) (sameF (Fin.last (n + 1 + 1)) (Fin.last (n + 1)).castSucc)))))))))

theorem realize_functionGraph (f X Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (functionGraphF f X Y).Realize a v ↔ functionGraph (v f) (v X) (v Y) := by
  simp only [functionGraphF, functionGraph, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_belongs, realize_graphAt,
    realize_pairCode, realize_same, allQ, exQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

def injectiveGraph (f X Y : M) : Prop :=
  ((functionGraph f X Y) ∧ (∀ x : M, (∀ y : M, (∀ z : M, (((graphAt f x z) ∧ (graphAt f y z)) → (x =
    y))))))

def injectiveGraphF (f X Y : Fin n) : Code n :=
  ((functionGraphF f X Y) ⊓ (allQ (allQ (allQ (impQ ((graphAtF f.castSucc.castSucc.castSucc (Fin.last
    n).castSucc.castSucc (Fin.last (n + 1 + 1))) ⊓ (graphAtF f.castSucc.castSucc.castSucc (Fin.last (n
    + 1)).castSucc (Fin.last (n + 1 + 1)))) (sameF (Fin.last n).castSucc.castSucc (Fin.last (n +
    1)).castSucc))))))

theorem realize_injectiveGraph (f X Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (injectiveGraphF f X Y).Realize a v ↔ injectiveGraph (v f) (v X) (v Y) := by
  simp only [injectiveGraphF, injectiveGraph, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_functionGraph, realize_graphAt, realize_same, allQ, impQ,
    Fin.snoc_last, Fin.snoc_castSucc]

def embeds (X Y : M) : Prop :=
  (∃ f : M, (injectiveGraph f X Y))

def embedsF (X Y : Fin n) : Code n :=
  (exQ (injectiveGraphF (Fin.last n) X.castSucc Y.castSucc))

theorem realize_embeds (X Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (embedsF X Y).Realize a v ↔ embeds (v X) (v Y) := by
  simp only [embedsF, embeds, BoundedFormula.realize_ex, realize_injectiveGraph, exQ, Fin.snoc_last,
    Fin.snoc_castSucc]

def powerSet (P X : M) : Prop :=
  (∀ Y : M, ((belongs Y P) ↔ (isSubset Y X)))

def powerSetF (P X : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) P.castSucc) (isSubsetF (Fin.last n) X.castSucc)))

theorem realize_powerSet (P X : Fin n) (a : Empty → M) (v : Fin n → M) :
    (powerSetF P X).Realize a v ↔ powerSet (v P) (v X) := by
  simp only [powerSetF, powerSet, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_belongs, realize_isSubset, allQ, iffQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- Every subset of the power set of ω is countable or admits an injection from the power set of ω. -/
def continuumHypothesis (M : Type u) [language.Structure M] : Prop :=
  (∃ w : M, (∃ P : M, ((omegaSet w) ∧ ((powerSet P w) ∧ (∀ A : M, ((isSubset A P) → ((embeds A w) ∨
    (embeds P A))))))))

def continuumHypothesisF : BooleanValued.SetTheory.Sentence :=
  (exQ (exQ ((omegaSetF (Fin.last 0).castSucc) ⊓ ((powerSetF (Fin.last (0 + 1)) (Fin.last 0).castSucc)
    ⊓ (allQ (impQ (isSubsetF (Fin.last (0 + 1 + 1)) (Fin.last (0 + 1)).castSucc) ((embedsF (Fin.last (0
    + 1 + 1)) (Fin.last 0).castSucc.castSucc) ⊔ (embedsF (Fin.last (0 + 1)).castSucc (Fin.last (0 + 1 +
    1))))))))))

theorem realize_continuumHypothesis (M : Type u) [language.Structure M] :
    (M ⊨ continuumHypothesisF) ↔ continuumHypothesis M := by
  change (BoundedFormula.Realize continuumHypothesisF (default : Empty → M) (default : Fin 0 → M)) ↔ _
  simp only [continuumHypothesisF, continuumHypothesis, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, realize_embeds, realize_isSubset, realize_omegaSet, realize_powerSet,
    allQ, exQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

def baireSpace (B w : M) : Prop :=
  (∀ f : M, ((belongs f B) ↔ (functionGraph f w w)))

def baireSpaceF (B w : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) B.castSucc) (functionGraphF (Fin.last n) w.castSucc w.castSucc)))

theorem realize_baireSpace (B w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (baireSpaceF B w).Realize a v ↔ baireSpace (v B) (v w) := by
  simp only [baireSpaceF, baireSpace, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_belongs, realize_functionGraph, allQ, iffQ, Fin.snoc_last, Fin.snoc_castSucc]

def intersectionSet (W U V : M) : Prop :=
  (∀ x : M, ((belongs x W) ↔ ((belongs x U) ∧ (belongs x V))))

def intersectionSetF (W U V : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) W.castSucc) ((belongsF (Fin.last n) U.castSucc) ⊓ (belongsF
    (Fin.last n) V.castSucc))))

theorem realize_intersectionSet (W U V : Fin n) (a : Empty → M) (v : Fin n → M) :
    (intersectionSetF W U V).Realize a v ↔ intersectionSet (v W) (v U) (v V) := by
  simp only [intersectionSetF, intersectionSet, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_belongs, allQ, iffQ, Fin.snoc_last, Fin.snoc_castSucc]

def unionSet (W A : M) : Prop :=
  (∀ x : M, ((belongs x W) ↔ (∃ U : M, ((belongs U A) ∧ (belongs x U)))))

def unionSetF (W A : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) W.castSucc) (exQ ((belongsF (Fin.last (n + 1))
    A.castSucc.castSucc) ⊓ (belongsF (Fin.last n).castSucc (Fin.last (n + 1)))))))

theorem realize_unionSet (W A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (unionSetF W A).Realize a v ↔ unionSet (v W) (v A) := by
  simp only [unionSetF, unionSet, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs, allQ, exQ, iffQ,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- Topologies are closed under unions of all internal subfamilies. -/
def topology (X T : M) : Prop :=
  ((belongs X T) ∧ ((∃ E : M, ((belongs E T) ∧ (isEmptySet E))) ∧ ((∀ U : M, ((belongs U T) → (isSubset
    U X))) ∧ ((∀ U : M, ((belongs U T) → (∀ V : M, ((belongs V T) → (∃ W : M, ((belongs W T) ∧
    (intersectionSet W U V))))))) ∧ (∀ A : M, ((isSubset A T) → (∃ W : M, ((belongs W T) ∧ (unionSet W
    A)))))))))

def topologyF (X T : Fin n) : Code n :=
  ((belongsF X T) ⊓ ((exQ ((belongsF (Fin.last n) T.castSucc) ⊓ (isEmptySetF (Fin.last n)))) ⊓ ((allQ
    (impQ (belongsF (Fin.last n) T.castSucc) (isSubsetF (Fin.last n) X.castSucc))) ⊓ ((allQ (impQ
    (belongsF (Fin.last n) T.castSucc) (allQ (impQ (belongsF (Fin.last (n + 1)) T.castSucc.castSucc)
    (exQ ((belongsF (Fin.last (n + 1 + 1)) T.castSucc.castSucc.castSucc) ⊓ (intersectionSetF (Fin.last
    (n + 1 + 1)) (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc))))))) ⊓ (allQ (impQ
    (isSubsetF (Fin.last n) T.castSucc) (exQ ((belongsF (Fin.last (n + 1)) T.castSucc.castSucc) ⊓
    (unionSetF (Fin.last (n + 1)) (Fin.last n).castSucc)))))))))

theorem realize_topology (X T : Fin n) (a : Empty → M) (v : Fin n → M) :
    (topologyF X T).Realize a v ↔ topology (v X) (v T) := by
  simp only [topologyF, topology, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_belongs, realize_intersectionSet,
    realize_isEmptySet, realize_isSubset, realize_unionSet, allQ, exQ, impQ, Fin.snoc_last,
    Fin.snoc_castSucc]

def covers (X V : M) : Prop :=
  (∀ x : M, ((belongs x X) → (∃ U : M, ((belongs U V) ∧ (belongs x U)))))

def coversF (X V : Fin n) : Code n :=
  (allQ (impQ (belongsF (Fin.last n) X.castSucc) (exQ ((belongsF (Fin.last (n + 1))
    V.castSucc.castSucc) ⊓ (belongsF (Fin.last n).castSucc (Fin.last (n + 1)))))))

theorem realize_covers (X V : Fin n) (a : Empty → M) (v : Fin n → M) :
    (coversF X V).Realize a v ↔ covers (v X) (v V) := by
  simp only [coversF, covers, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_belongs, allQ, exQ, impQ,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- An internal subcover is countable when it injects into the internal ω. -/
def lindelof (X T w : M) : Prop :=
  (∀ V : M, (((isSubset V T) ∧ (covers X V)) → (∃ D : M, ((isSubset D V) ∧ ((embeds D w) ∧ (covers X
    D))))))

def lindelofF (X T w : Fin n) : Code n :=
  (allQ (impQ ((isSubsetF (Fin.last n) T.castSucc) ⊓ (coversF X.castSucc (Fin.last n))) (exQ
    ((isSubsetF (Fin.last (n + 1)) (Fin.last n).castSucc) ⊓ ((embedsF (Fin.last (n + 1))
    w.castSucc.castSucc) ⊓ (coversF X.castSucc.castSucc (Fin.last (n + 1))))))))

theorem realize_lindelof (X T w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (lindelofF X T w).Realize a v ↔ lindelof (v X) (v T) (v w) := by
  simp only [lindelofF, lindelof, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_covers, realize_embeds,
    realize_isSubset, allQ, exQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

def cartesian (P X B : M) : Prop :=
  (∀ p : M, ((belongs p P) ↔ (∃ x : M, ((belongs x X) ∧ (∃ f : M, ((belongs f B) ∧ (pairCode p x
    f)))))))

def cartesianF (P X B : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) P.castSucc) (exQ ((belongsF (Fin.last (n + 1))
    X.castSucc.castSucc) ⊓ (exQ ((belongsF (Fin.last (n + 1 + 1)) B.castSucc.castSucc.castSucc) ⊓
    (pairCodeF (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 1 + 1)))))))))

theorem realize_cartesian (P X B : Fin n) (a : Empty → M) (v : Fin n → M) :
    (cartesianF P X B).Realize a v ↔ cartesian (v P) (v X) (v B) := by
  simp only [cartesianF, cartesian, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs, realize_pairCode, allQ,
    exQ, iffQ, Fin.snoc_last, Fin.snoc_castSucc]

def samePrefix (f g m : M) : Prop :=
  (∀ k : M, ((belongs k m) → (∀ z : M, ((graphAt f k z) ↔ (graphAt g k z)))))

def samePrefixF (f g m : Fin n) : Code n :=
  (allQ (impQ (belongsF (Fin.last n) m.castSucc) (allQ (iffQ (graphAtF f.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n + 1))) (graphAtF g.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n +
    1)))))))

theorem realize_samePrefix (f g m : Fin n) (a : Empty → M) (v : Fin n → M) :
    (samePrefixF f g m).Realize a v ↔ samePrefix (v f) (v g) (v m) := by
  simp only [samePrefixF, samePrefix, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_imp, realize_belongs, realize_graphAt, allQ, impQ, iffQ, Fin.snoc_last,
    Fin.snoc_castSucc]

/-- The rectangle V × [f restricted to m] is contained in U. -/
def rectangleInside (V B f m U : M) : Prop :=
  (∀ y : M, ((belongs y V) → (∀ g : M, ((belongs g B) → ((samePrefix f g m) → (graphAt U y g))))))

def rectangleInsideF (V B f m U : Fin n) : Code n :=
  (allQ (impQ (belongsF (Fin.last n) V.castSucc) (allQ (impQ (belongsF (Fin.last (n + 1))
    B.castSucc.castSucc) (impQ (samePrefixF f.castSucc.castSucc (Fin.last (n + 1)) m.castSucc.castSucc)
    (graphAtF U.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))))))))

theorem realize_rectangleInside (V B f m U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (rectangleInsideF V B f m U).Realize a v ↔ rectangleInside (v V) (v B) (v f) (v m) (v U) := by
  simp only [rectangleInsideF, rectangleInside, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_belongs, realize_graphAt, realize_samePrefix, allQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- Every point has a basic open rectangle contained in U. -/
def productOpen (U P X T B w : M) : Prop :=
  ((isSubset U P) ∧ (∀ x : M, ((belongs x X) → (∀ f : M, ((belongs f B) → ((graphAt U x f) → (∃ V : M,
    ((belongs V T) ∧ ((belongs x V) ∧ (∃ m : M, ((belongs m w) ∧ (rectangleInside V B f m U))))))))))))

def productOpenF (U P X T B w : Fin n) : Code n :=
  ((isSubsetF U P) ⊓ (allQ (impQ (belongsF (Fin.last n) X.castSucc) (allQ (impQ (belongsF (Fin.last (n
    + 1)) B.castSucc.castSucc) (impQ (graphAtF U.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n +
    1))) (exQ ((belongsF (Fin.last (n + 1 + 1)) T.castSucc.castSucc.castSucc) ⊓ ((belongsF (Fin.last
    n).castSucc.castSucc (Fin.last (n + 1 + 1))) ⊓ (exQ ((belongsF (Fin.last (n + 1 + 1 + 1))
    w.castSucc.castSucc.castSucc.castSucc) ⊓ (rectangleInsideF (Fin.last (n + 1 + 1)).castSucc
    B.castSucc.castSucc.castSucc.castSucc (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 1 + 1 +
    1)) U.castSucc.castSucc.castSucc.castSucc))))))))))))

theorem realize_productOpen (U P X T B w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (productOpenF U P X T B w).Realize a v ↔ productOpen (v U) (v P) (v X) (v T) (v B) (v w) := by
  simp only [productOpenF, productOpen, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_belongs, realize_graphAt,
    realize_isSubset, realize_rectangleInside, allQ, exQ, impQ, Fin.snoc_last, Fin.snoc_castSucc]

def productTopology (S P X T B w : M) : Prop :=
  (∀ U : M, ((belongs U S) ↔ (productOpen U P X T B w)))

def productTopologyF (S P X T B w : Fin n) : Code n :=
  (allQ (iffQ (belongsF (Fin.last n) S.castSucc) (productOpenF (Fin.last n) P.castSucc X.castSucc
    T.castSucc B.castSucc w.castSucc)))

theorem realize_productTopology (S P X T B w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (productTopologyF S P X T B w).Realize a v ↔ productTopology (v S) (v P) (v X) (v T) (v B) (v w) :=
      by
  simp only [productTopologyF, productTopology, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_belongs, realize_productOpen, allQ, iffQ, Fin.snoc_last, Fin.snoc_castSucc]

/-- Both the product set and its topology must exist in the model. -/
def productLindelof (X T B w : M) : Prop :=
  (∃ P : M, (∃ S : M, ((cartesian P X B) ∧ ((productTopology S P X T B w) ∧ ((topology P S) ∧ (lindelof
    P S w))))))

def productLindelofF (X T B w : Fin n) : Code n :=
  (exQ (exQ ((cartesianF (Fin.last n).castSucc X.castSucc.castSucc B.castSucc.castSucc) ⊓
    ((productTopologyF (Fin.last (n + 1)) (Fin.last n).castSucc X.castSucc.castSucc T.castSucc.castSucc
    B.castSucc.castSucc w.castSucc.castSucc) ⊓ ((topologyF (Fin.last n).castSucc (Fin.last (n + 1))) ⊓
    (lindelofF (Fin.last n).castSucc (Fin.last (n + 1)) w.castSucc.castSucc))))))

theorem realize_productLindelof (X T B w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (productLindelofF X T B w).Realize a v ↔ productLindelof (v X) (v T) (v B) (v w) := by
  simp only [productLindelofF, productLindelof, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_cartesian, realize_lindelof, realize_productTopology, realize_topology, exQ, Fin.snoc_last,
    Fin.snoc_castSucc]

/-- The internal conclusion of Theorem 1.1, with no separation assumption. -/
def noMichael (M : Type u) [language.Structure M] : Prop :=
  (∃ w : M, (∃ B : M, ((omegaSet w) ∧ ((baireSpace B w) ∧ (∀ X : M, (∀ T : M, (((topology X T) ∧
    (lindelof X T w)) → (productLindelof X T B w))))))))

def noMichaelF : BooleanValued.SetTheory.Sentence :=
  (exQ (exQ ((omegaSetF (Fin.last 0).castSucc) ⊓ ((baireSpaceF (Fin.last (0 + 1)) (Fin.last
    0).castSucc) ⊓ (allQ (allQ (impQ ((topologyF (Fin.last (0 + 1 + 1)).castSucc (Fin.last (0 + 1 + 1 +
    1))) ⊓ (lindelofF (Fin.last (0 + 1 + 1)).castSucc (Fin.last (0 + 1 + 1 + 1)) (Fin.last
    0).castSucc.castSucc.castSucc)) (productLindelofF (Fin.last (0 + 1 + 1)).castSucc (Fin.last (0 + 1
    + 1 + 1)) (Fin.last (0 + 1)).castSucc.castSucc (Fin.last 0).castSucc.castSucc.castSucc))))))))

theorem realize_noMichael (M : Type u) [language.Structure M] :
    (M ⊨ noMichaelF) ↔ noMichael M := by
  change (BoundedFormula.Realize noMichaelF (default : Empty → M) (default : Fin 0 → M)) ↔ _
  simp only [noMichaelF, noMichael, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_baireSpace, realize_lindelof,
    realize_omegaSet, realize_productLindelof, realize_topology, allQ, exQ, impQ, Fin.snoc_last,
    Fin.snoc_castSucc]

/-- The base theory, written entirely in the membership language. -/
def zfcCH : language.Theory := insert continuumHypothesisF ZFC.theory

theorem model_zfcCH_iff (M : Type u) [language.Structure M] :
    (M ⊨ zfcCH) ↔ (M ⊨ ZFC.theory) ∧ continuumHypothesis M := by
  constructor
  · intro h
    refine ⟨⟨fun φ hφ => h.realize_of_mem φ (Set.mem_insert_of_mem _ hφ)⟩, ?_⟩
    exact (realize_continuumHypothesis M).mp
      (h.realize_of_mem _ (Set.mem_insert _ _))
  · rintro ⟨h, hch⟩
    constructor
    intro φ hφ
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ
    · exact (realize_continuumHypothesis M).mpr hch
    · exact h.realize_of_mem φ hφ

open Michael.Forcing

variable {𝔹 : Type u} [CompleteBooleanAlgebra 𝔹]

/-- Boolean forcing of the internal statement, expressed using all prime
quotients containing the condition in the complementary filter. -/
theorem forces_noMichael_iff (p : 𝔹) :
    Forces p (sentenceTruth.{u,u} noMichaelF) ↔
      ∀ J : Order.Ideal 𝔹, ∀ [J.IsPrime], p ∉ J → noMichael (QuotModel J) := by
  simp only [forces_iff_quotients, realize_noMichael]

/-- A nonzero Boolean proof of the internal statement would give an
ordinary model of ZFC satisfying that statement. This implication does
not assert the existence of a forcing extension over a prescribed model. -/
theorem model_of_forces_noMichael {p : 𝔹} (hp : p ≠ ⊥)
    (h : Forces p (sentenceTruth.{u,u} noMichaelF)) :
    ∃ (J : Order.Ideal 𝔹) (_ : J.IsPrime),
      (QuotModel J ⊨ ZFC.theory) ∧ noMichael (QuotModel J) := by
  obtain ⟨J, hJ, _, hz, hn⟩ := exists_quotient_of_forces hp h
  exact ⟨J, hJ, hz, (realize_noMichael _).mp hn⟩

end Michael.Internal
