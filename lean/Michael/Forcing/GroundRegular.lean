module

public import Michael.Forcing.GroundBoolean
public import Michael.Forcing.GroundFormulaImage

/-!
# Regular lower sets of an order in a prescribed ground

All subsets used as inputs and outputs of the set operations are elements
of M. The external completion only supplies a target for the interpretation.
In particular no external completeness of the internal algebra is assumed.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R A B C D : M}

def groundLower (P R A : M) : Prop :=
  isSubset A P ∧ ∀ p q, graphAt R q p → belongs p A → belongs q A

def groundLowerF (P R A : Fin n) : Code n :=
  isSubsetF A P ⊓ allQ (allQ (impQ
    (graphAtF R.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)
    (impQ (belongsF (Fin.last n).castSucc A.castSucc.castSucc)
      (belongsF (Fin.last (n+1)) A.castSucc.castSucc))))

theorem realize_groundLower (P R A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLowerF P R A).Realize a v ↔ groundLower (v P) (v R) (v A) := by
  simp only [groundLowerF, groundLower, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_isSubset,
    realize_graphAt, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

/-- A condition and its strengthenings are read through the graph R.
For a preorder on P, the two graph tests already enforce membership in P. -/
def groundDenseAt (R p A : M) : Prop :=
  ∀ q, graphAt R q p → ∃ r, graphAt R r q ∧ belongs r A

def groundDenseAtF (R p A : Fin n) : Code n :=
  allQ (impQ (graphAtF R.castSucc (Fin.last n) p.castSucc)
    (exQ (graphAtF R.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc ⊓
      belongsF (Fin.last (n+1)) A.castSucc.castSucc)))

theorem realize_groundDenseAt (R p A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundDenseAtF R p A).Realize a v ↔ groundDenseAt (v R) (v p) (v A) := by
  simp only [groundDenseAtF, groundDenseAt, allQ, exQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_graphAt, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

def groundRegularization (P R A B : M) : Prop :=
  ∀ p, belongs p B ↔ belongs p P ∧ groundDenseAt R p A

def groundRegularizationF (P R A B : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) B.castSucc)
    (belongsF (Fin.last n) P.castSucc ⊓ groundDenseAtF R.castSucc (Fin.last n) A.castSucc))

theorem realize_groundRegularization (P R A B : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularizationF P R A B).Realize a v ↔
      groundRegularization (v P) (v R) (v A) (v B) := by
  simp only [groundRegularizationF, groundRegularization, allQ, iffQ,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_belongs, realize_groundDenseAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundRegular (P R A : M) : Prop :=
  groundLower P R A ∧ groundRegularization P R A A

def groundRegularF (P R A : Fin n) : Code n :=
  groundLowerF P R A ⊓ groundRegularizationF P R A A

theorem realize_groundRegular (P R A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularF P R A).Realize a v ↔ groundRegular (v P) (v R) (v A) := by
  simp only [groundRegularF, groundRegular, BoundedFormula.realize_inf,
    realize_groundLower, realize_groundRegularization]

def groundRegularCarrier (P R C : M) : Prop :=
  ∀ A, belongs A C ↔ groundRegular P R A

def groundRegularCarrierF (P R C : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) C.castSucc)
    (groundRegularF P.castSucc R.castSucc (Fin.last n)))

theorem realize_groundRegularCarrier (P R C : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularCarrierF P R C).Realize a v ↔ groundRegularCarrier (v P) (v R) (v C) := by
  simp only [groundRegularCarrierF, groundRegularCarrier, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_groundRegular, realize_belongs,
    Fin.snoc_last, Fin.snoc_castSucc]

theorem ground_regularization [M ⊨ ZFC.theory] (P R A : M) :
    ∃! B, groundRegularization P R A B := by
  obtain ⟨B,hB⟩ := ground_separate P (groundDenseAtF 0 2 1) ![R,A]
  simp only [realize_groundDenseAt] at hB
  have h : groundRegularization P R A B := hB
  exact ⟨B,h,fun D hd => extensionality fun p => (hd p).trans (h p).symm⟩

/-- The algebra's carrier is a set of M obtained by Separation on its power set. -/
theorem ground_regular_carrier [M ⊨ ZFC.theory] (P R : M) :
    ∃! C, groundRegularCarrier P R C := by
  obtain ⟨Q,hQ⟩ := ground_powerset P
  obtain ⟨C,hC⟩ := ground_separate Q (groundRegularF 0 1 2) ![P,R]
  simp only [realize_groundRegular,hQ] at hC
  have h : groundRegularCarrier P R C := fun A =>
    (hC A).trans ⟨And.right,fun hA => ⟨hA.1.1,hA⟩⟩
  exact ⟨C,h,fun D hd => extensionality fun A => (hd A).trans (h A).symm⟩

/-- Density closes to a regular lower set even on an arbitrary input.
Extensivity requires a lower input. -/
theorem groundRegularization.regular (h : groundRegularization P R A B)
    (ho : preorderOn P R) : groundRegular P R B := by
  have hl : groundLower P R B := by
    refine ⟨fun p hp => ((h p).mp hp).1,fun p q hqp hp => ?_⟩
    exact (h q).mpr ⟨(ho.2.1 q p hqp).1,fun r hrq =>
      ((h p).mp hp).2 r (ho.2.2 r q p hrq hqp)⟩
  refine ⟨hl,fun p => ⟨fun hp => ⟨hl.1 p hp,fun q hqp =>
    ⟨q,ho.1 q (ho.2.1 q p hqp).1,hl.2 p q hqp hp⟩⟩,?_⟩⟩
  rintro ⟨hp,hd⟩
  apply (h p).mpr
  refine ⟨hp,fun q hqp => ?_⟩
  obtain ⟨r,hrq,hr⟩ := hd q hqp
  obtain ⟨s,hsr,hs⟩ := ((h r).mp hr).2 r (ho.1 r (hl.1 r hr))
  exact ⟨s,ho.2.2 s r q hsr hrq,hs⟩

theorem groundRegularization.idempotent (h : groundRegularization P R A B)
    (ho : preorderOn P R) : groundRegularization P R B B :=
  (h.regular ho).2

theorem groundRegularization.inflationary (h : groundRegularization P R A B)
    (ho : preorderOn P R) (ha : groundLower P R A) : isSubset A B :=
  fun p hp => (h p).mpr ⟨ha.1 p hp,fun q hqp =>
    ⟨q,ho.1 q (ho.2.1 q p hqp).1,ha.2 p q hqp hp⟩⟩

theorem groundRegularization.mono (h : groundRegularization P R A B)
    (h' : groundRegularization P R C D) (hac : isSubset A C) : isSubset B D := by
  intro p hp
  obtain ⟨hpp,hd⟩ := (h p).mp hp
  refine (h' p).mpr ⟨hpp,fun q hqp => ?_⟩
  obtain ⟨r,hrq,hr⟩ := hd q hqp
  exact ⟨r,hrq,hac r hr⟩

/-- Interpretation of a ground subset of the preorder in the external completion. -/
noncomputable def groundRegularMap (ho : preorderOn P R) (A : M) :
    Completion (GroundCondition ho) :=
  groundRegion ho (fun p => belongs p A)

/-- A is the exact set in M of conditions below b. -/
def groundRegularRep (ho : preorderOn P R) (A : M)
    (b : Completion (GroundCondition ho)) : Prop :=
  isSubset A P ∧ ∀ p : GroundCondition ho, belongs p.val A ↔ value p ≤ b

variable {ho : preorderOn P R} {a b : Completion (GroundCondition ho)}

theorem groundLower.dense_iff (hA : groundLower P R A) (p : GroundCondition ho) :
    groundDenseAt R p.val A ↔ value p ≤ groundRegularMap ho A := by
  have hl : IsLowerSet {q : GroundCondition ho | belongs q.val A} :=
    fun {_ _} hqp hp => hA.2 _ _ hqp hp
  rw [groundRegularMap,groundRegion,← denseBelow_iff hl]
  constructor
  · intro h q hqp
    obtain ⟨r,hrq,hr⟩ := h q.val hqp
    exact ⟨⟨r,hA.1 r hr⟩,hr,hrq⟩
  · intro h q hqp
    obtain ⟨r,hr,hrq⟩ := h ⟨q,(ho.2.1 q p.val hqp).1⟩ hqp
    exact ⟨r.val,hrq,hr⟩

theorem groundRegularization.rep (h : groundRegularization P R A B)
    (ho : preorderOn P R) (ha : groundLower P R A) :
    groundRegularRep ho B (groundRegularMap ho A) := by
  refine ⟨fun p hp => ((h p).mp hp).1,fun p => ?_⟩
  rw [h, and_iff_right p.property, ha.dense_iff p]

theorem groundRegular.rep (h : groundRegular P R A) (ho : preorderOn P R) :
    groundRegularRep ho A (groundRegularMap ho A) :=
  h.2.rep ho h.1

theorem groundRegularRep.regular (h : groundRegularRep ho A a) :
    groundRegular P R A := by
  have hl : groundLower P R A := by
    refine ⟨h.1,fun p q hqp hp => ?_⟩
    have hp' := (h.2 ⟨p,h.1 p hp⟩).mp hp
    exact (h.2 ⟨q,(ho.2.1 q p hqp).1⟩).mpr ((value_mono hqp).trans hp')
  refine ⟨hl,fun p => ⟨fun hp => ⟨h.1 p hp,fun q hqp =>
    ⟨q,ho.1 q (ho.2.1 q p hqp).1,hl.2 p q hqp hp⟩⟩,?_⟩⟩
  rintro ⟨hp,hd⟩
  apply (h.2 ⟨p,hp⟩).mpr
  apply le_iff_dense.mpr
  intro q hqp
  obtain ⟨r,hrq,hr⟩ := hd q.val hqp
  exact ⟨⟨r,h.1 r hr⟩,hrq,(h.2 _).mp hr⟩

theorem groundRegularRep.le_iff (ha : groundRegularRep ho A a)
    (hb : groundRegularRep ho B b) : a ≤ b ↔ isSubset A B := by
  constructor
  · intro h p hp
    let q : GroundCondition ho := ⟨p,ha.1 p hp⟩
    exact (hb.2 q).mpr (((ha.2 q).mp hp).trans h)
  · intro h p hp
    exact value_le_iff_mem.mp ((hb.2 p).mp
      (h p.val ((ha.2 p).mpr (value_le_iff_mem.mpr hp))))

theorem groundRegularRep.map_eq (h : groundRegularRep ho A a) :
    groundRegularMap ho A = a := by
  have h' := h.regular.rep ho
  exact le_antisymm ((h'.le_iff h).mpr fun _ => id) ((h.le_iff h').mpr fun _ => id)

theorem groundRegularRep.unique [M ⊨ ZFC.theory] (ha : groundRegularRep ho A a)
    (hb : groundRegularRep ho B a) : A = B :=
  extensionality fun p => ⟨(ha.le_iff hb).mp le_rfl p,(hb.le_iff ha).mp le_rfl p⟩

theorem groundRegularMap_le_iff (ho : preorderOn P R) (ha : groundRegular P R A)
    (hb : groundRegular P R B) :
    groundRegularMap ho A ≤ groundRegularMap ho B ↔ isSubset A B :=
  (ha.rep ho).le_iff (hb.rep ho)

theorem groundRegularCarrier.injective [M ⊨ ZFC.theory] (h : groundRegularCarrier P R C)
    (ho : preorderOn P R) : Set.InjOn (groundRegularMap ho) {A | belongs A C} := by
  intro A hA B hB he
  exact (((h A).mp hA).rep ho).unique (he.symm ▸ ((h B).mp hB).rep ho :
    groundRegularRep ho B (groundRegularMap ho A))

/-- Formula values over precisely the names of M have unique representatives
in the ground algebra. This includes formulas with unbounded quantifiers. -/
theorem groundBoolean_regular [M ⊨ ZFC.theory] (ho : preorderOn P R)
    (h : groundRegularCarrier P R C) (φ : Code n) (v : Fin n → GroundName P) :
    ∃! A, belongs A C ∧ groundRegularMap ho A =
      BooleanValued.FirstOrder.BoundedFormula.truth (groundBoolean ho) φ default v := by
  obtain ⟨A,hA⟩ := groundBoolean_internal ho φ v
  have ha : groundRegularRep ho A
      (BooleanValued.FirstOrder.BoundedFormula.truth (groundBoolean ho) φ default v) := hA
  exact ⟨A,⟨(h A).mpr ha.regular,ha.map_eq⟩,
    fun B hb => h.injective ho hb.1 ((h A).mpr ha.regular) (hb.2.trans ha.map_eq.symm)⟩

end Michael.Internal
