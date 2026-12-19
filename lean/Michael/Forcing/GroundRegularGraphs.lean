module

public import Michael.Forcing.GroundRegularOperations
public import Michael.Forcing.GroundEmbeddings

/-!
# Internal graphs for the ground algebra

The order graph is inclusion. The condition map is the regularized
principal cone. Complement has domain C and the two lattice operations
have domain the power set of C in the given ground.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R A C D X p : M} {ho : preorderOn P R}

/-- The coefficient of the canonical name for the generic filter at p. -/
def groundRegularCone (P R p D : M) : Prop :=
  ∀ q, belongs q D ↔ belongs q P ∧
    ∀ r, graphAt R r q → ∃ s, graphAt R s r ∧ graphAt R s p

def groundRegularConeF (P R p D : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc) (belongsF (Fin.last n) P.castSucc ⊓
    allQ (impQ (graphAtF R.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)
      (exQ (graphAtF R.castSucc.castSucc.castSucc (Fin.last (n+2)) (Fin.last (n+1)).castSucc ⊓
        graphAtF R.castSucc.castSucc.castSucc (Fin.last (n+2)) p.castSucc.castSucc.castSucc)))))

theorem realize_groundRegularCone (P R p D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularConeF P R p D).Realize a v ↔
      groundRegularCone (v P) (v R) (v p) (v D) := by
  simp only [groundRegularConeF, groundRegularCone, allQ, exQ, iffQ, impQ,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp, realize_belongs, realize_graphAt,
    Fin.snoc_last, Fin.snoc_castSucc]

theorem groundRegularCone.rep (h : groundRegularCone P R p D) (ho : preorderOn P R)
    (hp : belongs p P) : groundRegularRep ho D (value ⟨p,hp⟩) := by
  refine ⟨fun q hq => ((h q).mp hq).1,fun q => ?_⟩
  rw [h,and_iff_right q.property,value_le_value]
  constructor
  · intro hd r hrq
    obtain ⟨s,hsr,hsp⟩ := hd r.val hrq
    exact ⟨⟨s,(ho.2.1 s p hsp).1⟩,hsr,hsp⟩
  · intro hd r hrq
    obtain ⟨s,hsr,hsp⟩ := hd ⟨r,(ho.2.1 r q.val hrq).1⟩ hrq
    exact ⟨s.val,hsr,hsp⟩

theorem groundRegularCone.subset_iff (h : groundRegularCone P R p D) (ho : preorderOn P R)
    (hp : belongs p P) (ha : groundRegular P R A) :
    isSubset D A ↔ belongs p A :=
  ((h.rep ho hp).le_iff (ha.rep ho)).symm.trans ((ha.rep ho).2 ⟨p,hp⟩).symm

variable [M ⊨ ZFC.theory]

theorem ground_regular_cone (P R p : M) : ∃! D, groundRegularCone P R p D := by
  obtain ⟨D,hD⟩ := ground_separate P
    (allQ (impQ (graphAtF 0 3 2) (exQ (graphAtF 0 4 3 ⊓ graphAtF 0 4 1)))) ![R,p]
  simp only [allQ,impQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hD
  have h : groundRegularCone P R p D := hD
  exact ⟨D,h,fun E he => extensionality fun q => (he q).trans (h q).symm⟩

/-- Replacement with a prescribed codomain and a proof of definability. -/
theorem ground_definable_function (A B : M) (φ : Code (n+2)) (v : Fin n → M)
    (r : M → M → Prop)
    (hr : ∀ x y, φ.Realize default (Fin.snoc (Fin.snoc v x) y) ↔ r x y)
    (ht : ∀ x, belongs x A → ∃! y, r x y)
    (hb : ∀ x, belongs x A → ∀ y, r x y → belongs y B) :
    ∃ f, functionGraph f A B ∧ ∀ x, belongs x A → ∀ y, graphAt f x y ↔ r x y := by
  obtain ⟨D,f,hf,h⟩ := ground_function A φ v (fun x hx => by
    simp only [hr]
    exact ht x hx)
  simp only [hr] at h
  refine ⟨f,hf.1.widen ?_,h⟩
  intro y hy
  obtain ⟨x,hx,he⟩ := hf.2 y hy
  exact hb x hx y ((h x hx y).mp he)

theorem groundRegularCarrier.order (hC : groundRegularCarrier P R C) :
    ∃ L, preorderOn C L ∧ (∀ A B, graphAt L A B ↔
      groundRegular P R A ∧ groundRegular P R B ∧ isSubset A B) ∧
      ∀ A B, graphAt L A B → graphAt L B A → A = B := by
  obtain ⟨L,hL⟩ := ground_graph C C (isSubsetF 0 1) (default : Fin 0 → M)
  simp only [realize_isSubset] at hL
  have he (A B : M) : graphAt L A B ↔
      groundRegular P R A ∧ groundRegular P R B ∧ isSubset A B := by
    constructor
    · rintro ⟨z,hz,hpair⟩
      obtain ⟨x,hx,y,hy,hxy,hpair'⟩ := (hL z).mp hz
      obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
      exact ⟨(hC A).mp hx,(hC B).mp hy,hxy⟩
    · rintro ⟨ha,hb,hab⟩
      obtain ⟨z,hz⟩ := pairCode_exists A B
      exact ⟨z,(hL z).mpr ⟨A,(hC A).mpr ha,B,(hC B).mpr hb,hab,hz⟩,hz⟩
  refine ⟨L,⟨?_,?_,?_⟩,he,?_⟩
  · exact fun A ha => (he A A).mpr ⟨(hC A).mp ha,(hC A).mp ha,fun _ => id⟩
  · intro A B h
    obtain ⟨ha,hb,_⟩ := (he A B).mp h
    exact ⟨(hC A).mpr ha,(hC B).mpr hb⟩
  · intro A B D hab hbd
    obtain ⟨ha,_,h⟩ := (he A B).mp hab
    obtain ⟨_,hd,k⟩ := (he B D).mp hbd
    exact (he A D).mpr ⟨ha,hd,fun p hp => k p (h p hp)⟩
  · exact fun A B hab hba => extensionality fun p =>
      ⟨((he A B).mp hab).2.2 p,((he B A).mp hba).2.2 p⟩

theorem groundRegularCarrier.coneGraph (hC : groundRegularCarrier P R C)
    (ho : preorderOn P R) :
    ∃ f, functionGraph f P C ∧
      ∀ p, belongs p P → ∀ D, graphAt f p D ↔ groundRegularCone P R p D :=
  ground_definable_function P C (groundRegularConeF 0 1 2 3) ![P,R] (groundRegularCone P R)
    (fun _ _ => realize_groundRegularCone _ _ _ _ _ _) (fun p _ => ground_regular_cone P R p)
    (fun _ hp D hd => (hC D).mpr (hd.rep ho hp).regular)

theorem groundRegularCarrier.complGraph (hC : groundRegularCarrier P R C)
    (ho : preorderOn P R) :
    ∃ f, functionGraph f C C ∧
      ∀ A, belongs A C → ∀ D, graphAt f A D ↔ groundRegularCompl P R A D :=
  ground_definable_function C C (groundRegularComplF 0 1 2 3) ![P,R] (groundRegularCompl P R)
    (fun _ _ => realize_groundRegularCompl _ _ _ _ _ _) (fun A _ => ground_regular_compl P R A)
    (fun A ha D hd => (hC D).mpr ((((hC A).mp ha).rep ho).compl hd).regular)

theorem groundRegularCarrier.joinGraph (hC : groundRegularCarrier P R C)
    (ho : preorderOn P R) {E : M} (he : powerSet E C) :
    ∃ f, functionGraph f E C ∧
      ∀ X, belongs X E → ∀ D, graphAt f X D ↔ groundRegularJoin P R X D :=
  ground_definable_function E C (groundRegularJoinF 0 1 2 3) ![P,R] (groundRegularJoin P R)
    (fun _ _ => realize_groundRegularJoin _ _ _ _ _ _) (fun X _ => ground_regular_join P R X)
    (fun X hx _ hd => (hC.join ho ((he X).mp hx) hd).1)

theorem groundRegularCarrier.meetGraph (hC : groundRegularCarrier P R C)
    (ho : preorderOn P R) {E : M} (he : powerSet E C) :
    ∃ f, functionGraph f E C ∧
      ∀ X, belongs X E → ∀ D, graphAt f X D ↔ groundRegularMeet P X D :=
  ground_definable_function E C (groundRegularMeetF 0 1 2) ![P] (groundRegularMeet P)
    (fun _ _ => realize_groundRegularMeet _ _ _ _ _) (fun X _ => ground_regular_meet P X)
    (fun X hx _ hd => (hC.meet ho ((he X).mp hx) hd).1)

end Michael.Internal
