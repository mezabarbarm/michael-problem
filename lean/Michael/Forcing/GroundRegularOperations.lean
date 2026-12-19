module

public import Michael.Forcing.GroundRegular

/-!
# Operations on the ground algebra

A join in M is the regularization of an internal union. A meet in M
is intersection within P, including when the family is empty. Each
operation below is given by a formula and has a unique output in M.
The comparison with the external completion uses exactly the members
of the supplied family.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R A B C D X : M} {ho : preorderOn P R}
variable {a b : Completion (GroundCondition ho)}

def groundRegularCompl (P R A B : M) : Prop :=
  ∀ p, belongs p B ↔ belongs p P ∧ ∀ q, graphAt R q p → ¬ belongs q A

def groundRegularComplF (P R A B : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) B.castSucc) (belongsF (Fin.last n) P.castSucc ⊓
    allQ (impQ (graphAtF R.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)
      (notQ (belongsF (Fin.last (n+1)) A.castSucc.castSucc)))))

theorem realize_groundRegularCompl (P R A B : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularComplF P R A B).Realize a v ↔
      groundRegularCompl (v P) (v R) (v A) (v B) := by
  simp only [groundRegularComplF, groundRegularCompl, allQ, iffQ, impQ, notQ,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_belongs, realize_graphAt,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundRegularJoin (P R X D : M) : Prop :=
  ∃ U, unionSet U X ∧ groundRegularization P R U D

def groundRegularJoinF (P R X D : Fin n) : Code n :=
  exQ (unionSetF (Fin.last n) X.castSucc ⊓
    groundRegularizationF P.castSucc R.castSucc (Fin.last n) D.castSucc)

theorem realize_groundRegularJoin (P R X D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularJoinF P R X D).Realize a v ↔
      groundRegularJoin (v P) (v R) (v X) (v D) := by
  simp only [groundRegularJoinF, groundRegularJoin, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_unionSet, realize_groundRegularization,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundRegularMeet (P X D : M) : Prop :=
  ∀ p, belongs p D ↔ belongs p P ∧ ∀ A, belongs A X → belongs p A

def groundRegularMeetF (P X D : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc) (belongsF (Fin.last n) P.castSucc ⊓
    allQ (impQ (belongsF (Fin.last (n+1)) X.castSucc.castSucc)
      (belongsF (Fin.last n).castSucc (Fin.last (n+1))))))

theorem realize_groundRegularMeet (P X D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularMeetF P X D).Realize a v ↔ groundRegularMeet (v P) (v X) (v D) := by
  simp only [groundRegularMeetF, groundRegularMeet, allQ, iffQ, impQ,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

def groundRegularSup (P R A B D : M) : Prop :=
  ∃ X, doubleton X A B ∧ groundRegularJoin P R X D

def groundRegularSupF (P R A B D : Fin n) : Code n :=
  exQ (doubletonF (Fin.last n) A.castSucc B.castSucc ⊓
    groundRegularJoinF P.castSucc R.castSucc (Fin.last n) D.castSucc)

theorem realize_groundRegularSup (P R A B D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularSupF P R A B D).Realize a v ↔
      groundRegularSup (v P) (v R) (v A) (v B) (v D) := by
  simp only [groundRegularSupF, groundRegularSup, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_doubleton, realize_groundRegularJoin,
    Fin.snoc_last, Fin.snoc_castSucc]

section Construction
variable [M ⊨ ZFC.theory]

theorem ground_regular_compl (P R A : M) : ∃! B, groundRegularCompl P R A B := by
  obtain ⟨B,hB⟩ := ground_separate P
    (allQ (impQ (graphAtF 0 3 2) (notQ (belongsF 3 1)))) ![R,A]
  simp only [allQ,impQ,notQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_not,realize_graphAt,realize_belongs] at hB
  have h : groundRegularCompl P R A B := hB
  exact ⟨B,h,fun D hd => extensionality fun p => (hd p).trans (h p).symm⟩

theorem ground_regular_join (P R X : M) : ∃! D, groundRegularJoin P R X D := by
  obtain ⟨U,hU⟩ := ground_union X
  obtain ⟨D,hD,hu⟩ := ground_regularization P R U
  refine ⟨D,⟨U,hU,hD⟩,?_⟩
  rintro E ⟨V,hV,hE⟩
  have he : V = U := extensionality fun p => (hV p).trans (hU p).symm
  exact hu E (he ▸ hE)

theorem ground_regular_meet (P X : M) : ∃! D, groundRegularMeet P X D := by
  obtain ⟨D,hD⟩ := ground_separate P (allQ (impQ (belongsF 2 0) (belongsF 1 2))) ![X]
  simp only [allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs] at hD
  have h : groundRegularMeet P X D := hD
  exact ⟨D,h,fun E he => extensionality fun p => (he p).trans (h p).symm⟩

theorem ground_regular_sup (P R A B : M) : ∃! D, groundRegularSup P R A B D := by
  obtain ⟨X,hX⟩ := doubleton_exists A B
  obtain ⟨D,hD,hu⟩ := ground_regular_join P R X
  refine ⟨D,⟨X,hX,hD⟩,?_⟩
  rintro E ⟨Y,hY,hE⟩
  have he : Y = X := extensionality fun p => (hY p).trans (hX p).symm
  exact hu E (he ▸ hE)

theorem ground_regular_inf (A B : M) : ∃! D, intersectionSet D A B := by
  obtain ⟨D,hD⟩ := ground_separate A (belongsF 1 0) ![B]
  simp only [realize_belongs] at hD
  have h : intersectionSet D A B := hD
  exact ⟨D,h,fun E he => extensionality fun p => (he p).trans (h p).symm⟩

end Construction

theorem groundRegularRep.top (ho : preorderOn P R) : groundRegularRep ho P ⊤ :=
  ⟨fun _ => id,fun p => iff_of_true p.property le_top⟩

theorem groundRegularRep.bot (ho : preorderOn P R) (h : isEmptySet A) :
    groundRegularRep ho A ⊥ :=
  ⟨fun p hp => (h p hp).elim,fun p => iff_of_false (h p.val)
    (fun he => value_ne_bot p (bot_unique he))⟩

theorem groundRegularRep.compl (ha : groundRegularRep ho A a) (h : groundRegularCompl P R A B) :
    groundRegularRep ho B aᶜ := by
  refine ⟨fun p hp => ((h p).mp hp).1,fun p => ?_⟩
  rw [h, and_iff_right p.property, value_le_iff_mem]
  change _ ↔ p ∈ a.valᶜ
  rw [mem_compl_iff]
  constructor
  · exact fun hc q hqp hq => hc q.val hqp ((ha.2 q).mpr (value_le_iff_mem.mpr hq))
  · intro hc q hqp hq
    let r : GroundCondition ho := ⟨q,ha.1 q hq⟩
    exact hc r hqp (value_le_iff_mem.mp ((ha.2 r).mp hq))

theorem groundRegularRep.inf (ha : groundRegularRep ho A a) (hb : groundRegularRep ho B b)
    (h : intersectionSet D A B) : groundRegularRep ho D (a ⊓ b) := by
  refine ⟨fun p hp => ha.1 p ((h p).mp hp).1,fun p => ?_⟩
  rw [h,ha.2 p,hb.2 p,le_inf_iff]

/-- The region of the internal union is the join of the member regions. -/
theorem groundRegularMap_union {U : M} (ho : preorderOn P R) (hU : unionSet U X) :
    groundRegularMap ho U = ⨆ A : {A // belongs A X}, groundRegularMap ho A.val := by
  unfold groundRegularMap groundRegion
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨A,hA,hpA⟩ := (hU p.val).mp hp
    exact le_iSup_of_le ⟨A,hA⟩ (le_sSup ⟨p,hpA,rfl⟩)
  · refine iSup_le fun A => sSup_le ?_
    rintro _ ⟨p,hp,rfl⟩
    exact le_sSup ⟨p,(hU p.val).mpr ⟨A.val,A.property,hp⟩,rfl⟩

theorem groundRegularJoin.rep (h : groundRegularJoin P R X D) (ho : preorderOn P R)
    (hx : ∀ A, belongs A X → groundLower P R A) :
    groundRegularRep ho D (⨆ A : {A // belongs A X}, groundRegularMap ho A.val) := by
  obtain ⟨U,hU,hd⟩ := h
  rw [← groundRegularMap_union ho hU]
  apply hd.rep ho
  constructor
  · intro p hp
    obtain ⟨A,hA,hpA⟩ := (hU p).mp hp
    exact (hx A hA).1 p hpA
  · intro p q hqp hp
    obtain ⟨A,hA,hpA⟩ := (hU p).mp hp
    exact (hU q).mpr ⟨A,hA,(hx A hA).2 p q hqp hpA⟩

theorem groundRegularMeet.rep (h : groundRegularMeet P X D) (ho : preorderOn P R)
    (hx : ∀ A, belongs A X → groundRegular P R A) :
    groundRegularRep ho D (⨅ A : {A // belongs A X}, groundRegularMap ho A.val) := by
  refine ⟨fun p hp => ((h p).mp hp).1,fun p => ?_⟩
  rw [h,and_iff_right p.property,le_iInf_iff]
  exact ⟨fun hp A => (((hx A.val A.property).rep ho).2 p).mp (hp A.val A.property),
    fun hp A hA => (((hx A hA).rep ho).2 p).mpr (hp ⟨A,hA⟩)⟩

theorem groundRegularRep.sup (ha : groundRegularRep ho A a) (hb : groundRegularRep ho B b)
    (h : groundRegularSup P R A B D) : groundRegularRep ho D (a ⊔ b) := by
  obtain ⟨X,hX,hD⟩ := h
  have hl (U : M) (hu : belongs U X) : groundLower P R U := by
    rcases (hX U).mp hu with rfl|rfl
    · exact ha.regular.1
    · exact hb.regular.1
  have he : (⨆ U : {U // belongs U X}, groundRegularMap ho U.val) = a ⊔ b := by
    apply le_antisymm
    · apply iSup_le
      rintro ⟨U,hU⟩
      rcases (hX U).mp hU with rfl|rfl
      · exact ha.map_eq.le.trans le_sup_left
      · exact hb.map_eq.le.trans le_sup_right
    · exact sup_le (le_iSup_of_le ⟨A,(hX A).mpr (.inl rfl)⟩ ha.map_eq.ge)
        (le_iSup_of_le ⟨B,(hX B).mpr (.inr rfl)⟩ hb.map_eq.ge)
  rw [← he]
  exact hD.rep ho hl

/-- An internal family has an internal least upper bound. The order
comparison uses inclusion of subsets of P. -/
theorem groundRegularCarrier.join (hC : groundRegularCarrier P R C) (ho : preorderOn P R)
    (hx : isSubset X C) (h : groundRegularJoin P R X D) :
    belongs D C ∧
    groundRegularMap ho D = (⨆ A : {A // belongs A X}, groundRegularMap ho A.val) ∧
    ∀ B, belongs B C → (isSubset D B ↔ ∀ A, belongs A X → isSubset A B) := by
  have hA (A : M) (ha : belongs A X) := (hC A).mp (hx A ha)
  have hd := h.rep ho (fun A ha => (hA A ha).1)
  refine ⟨(hC D).mpr hd.regular,hd.map_eq,fun B hb => ?_⟩
  have hB := ((hC B).mp hb).rep ho
  rw [← hd.le_iff hB,iSup_le_iff]
  exact ⟨fun h A ha => (((hA A ha).rep ho).le_iff hB).mp (h ⟨A,ha⟩),
    fun h A => (((hA A.val A.property).rep ho).le_iff hB).mpr (h A.val A.property)⟩

theorem groundRegularCarrier.meet (hC : groundRegularCarrier P R C) (ho : preorderOn P R)
    (hx : isSubset X C) (h : groundRegularMeet P X D) :
    belongs D C ∧
    groundRegularMap ho D = (⨅ A : {A // belongs A X}, groundRegularMap ho A.val) ∧
    ∀ B, belongs B C → (isSubset B D ↔ ∀ A, belongs A X → isSubset B A) := by
  have hA (A : M) (ha : belongs A X) := (hC A).mp (hx A ha)
  have hd := h.rep ho hA
  refine ⟨(hC D).mpr hd.regular,hd.map_eq,fun B hb => ?_⟩
  have hB := ((hC B).mp hb).rep ho
  rw [← hB.le_iff hd,le_iInf_iff]
  exact ⟨fun h A ha => (hB.le_iff ((hA A ha).rep ho)).mp (h ⟨A,ha⟩),
    fun h A => (hB.le_iff ((hA A.val A.property).rep ho)).mpr (h A.val A.property)⟩

end Michael.Internal
