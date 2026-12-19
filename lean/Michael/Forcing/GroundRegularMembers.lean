module

public import Michael.Forcing.GroundRegularOrder
public import Michael.Forcing.GroundRegularReader

/-!
# Internal codes for all total members of a name

The index set J consists of the immediate children of the carrier name
Q. A total member x is coded by the graph of the Boolean values of
x = z for z in J. Equal codes give forced equality, since below every
condition a member of Q is locally equal to one of its children.

These graphs live in the internal power set of a bound for J × C.
Separation can quantify over arbitrary names of M to form their set U.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q J C U x y z f g p : M}

def groundChildren (J Q : M) : Prop :=
  ∀ z, belongs z J ↔ ∃ s, graphAt Q z s

def groundChildrenF (J Q : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) J.castSucc)
    (exQ (graphAtF Q.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundChildren (J Q : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundChildrenF J Q).Realize a v ↔ groundChildren (v J) (v Q) := by
  simp only [groundChildrenF,groundChildren,allQ,exQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_iff,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundEqualityValue (P R x z A : M) : Prop :=
  ∀ p, belongs p A ↔ groundForceEq P R p x z

def groundEqualityValueF (P R x z A : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) A.castSucc)
    (groundForceEqF P.castSucc R.castSucc (Fin.last n) x.castSucc z.castSucc))

theorem realize_groundEqualityValue (P R x z A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundEqualityValueF P R x z A).Realize a v ↔
      groundEqualityValue (v P) (v R) (v x) (v z) (v A) := by
  simp only [groundEqualityValueF,groundEqualityValue,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,realize_belongs,realize_groundForceEq,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRegularRealizes (P R Q f x : M) : Prop :=
  groundName P x ∧ (∀ p, belongs p P → groundForceMem P R p x Q) ∧
    ∀ z A, graphAt f z A → groundEqualityValue P R x z A

def groundRegularRealizesF (P R Q f x : Fin n) : Code n :=
  groundNameF P x ⊓ (allQ (impQ (belongsF (Fin.last n) P.castSucc)
    (groundForceMemF P.castSucc R.castSucc (Fin.last n) x.castSucc Q.castSucc)) ⊓
    allQ (allQ (impQ (graphAtF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
      (groundEqualityValueF P.castSucc.castSucc R.castSucc.castSucc x.castSucc.castSucc
        (Fin.last n).castSucc (Fin.last (n+1))))))

theorem realize_groundRegularRealizes (P R Q f x : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularRealizesF P R Q f x).Realize a v ↔
      groundRegularRealizes (v P) (v R) (v Q) (v f) (v x) := by
  simp only [groundRegularRealizesF,groundRegularRealizes,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_inf,BoundedFormula.realize_imp,realize_groundName,
    realize_belongs,realize_graphAt,realize_groundForceMem,realize_groundEqualityValue,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRegularMembers (P R Q J C U : M) : Prop :=
  ∀ f, belongs f U ↔ functionGraph f J C ∧ ∃ x, groundRegularRealizes P R Q f x

def groundRegularMembersF (P R Q J C U : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) U.castSucc)
    (functionGraphF (Fin.last n) J.castSucc C.castSucc ⊓
      exQ (groundRegularRealizesF P.castSucc.castSucc R.castSucc.castSucc Q.castSucc.castSucc
        (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundRegularMembers (P R Q J C U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularMembersF P R Q J C U).Realize a v ↔
      groundRegularMembers (v P) (v R) (v Q) (v J) (v C) (v U) := by
  simp only [groundRegularMembersF,groundRegularMembers,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_functionGraph,
    realize_groundRegularRealizes,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_children (hq : groundName P Q) : ∃! J, groundChildren J Q := by
  obtain ⟨V,hQ,hv⟩ := hq
  obtain ⟨J,hJ⟩ := ground_separate V (exQ (graphAtF 0 1 2)) ![Q]
  simp only [exQ,BoundedFormula.realize_ex,realize_graphAt] at hJ
  have h : groundChildren J Q := by
    intro z
    refine (hJ z).trans ⟨And.right,fun hz => ⟨?_,hz⟩⟩
    obtain ⟨_,he⟩ := hz
    exact hv.child_mem hQ he
  exact ⟨J,h,fun _ h' => extensionality fun z => (h' z).trans (h z).symm⟩

theorem ground_equality_value (P R x z : M) : ∃! A, groundEqualityValue P R x z A := by
  obtain ⟨A,hA⟩ := ground_separate P (groundForceEqF 0 1 4 2 3) ![P,R,x,z]
  simp only [realize_groundForceEq] at hA
  have h : groundEqualityValue P R x z A :=
    fun p => (hA p).trans ⟨And.right,fun hp => ⟨hp.1,hp⟩⟩
  exact ⟨A,h,fun _ h' => extensionality fun p => (h' p).trans (h p).symm⟩

theorem groundEqualityValue.rep {A : M} (h : groundEqualityValue P R x z A)
    (ho : preorderOn P R) (hx : groundName P x) (hz : groundName P z) :
    groundRegularRep ho A ((groundBoolean ho).eqVal ⟨x,hx⟩ ⟨z,hz⟩) :=
  ⟨fun p hp => ((h p).mp hp).1,fun p => (h p.val).trans
    (groundBoolean_eq_iff ho p ⟨x,hx⟩ ⟨z,hz⟩).symm⟩

theorem ground_regular_members (P R Q J C : M) : ∃! U, groundRegularMembers P R Q J C U := by
  obtain ⟨B,hB⟩ := ground_pair_bound J C
  obtain ⟨E,hE⟩ := ground_powerset B
  obtain ⟨U,hU⟩ := ground_separate E
    (functionGraphF 5 3 4 ⊓ exQ (groundRegularRealizesF 0 1 2 5 6)) ![P,R,Q,J,C]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_functionGraph,realize_groundRegularRealizes] at hU
  have h : groundRegularMembers P R Q J C U := by
    intro f
    refine (hU f).trans ⟨And.right,fun hf => ⟨(hE f).mpr ?_,hf⟩⟩
    intro a ha
    obtain ⟨z,hz,A,hA,hp⟩ := hf.1.1 a ha
    exact hB z hz A hA a hp
  exact ⟨U,h,fun _ h' => extensionality fun f => (h' f).trans (h f).symm⟩

theorem groundRegularRealizes.unique_code (h : groundRegularRealizes P R Q f x)
    (h' : groundRegularRealizes P R Q g x) (hf : functionOn f J) (hg : functionOn g J) :
    f = g := by
  apply hf.ext hg
  intro z hz A
  obtain ⟨B,hB,_⟩ := hf.entry hz
  obtain ⟨D,hD,_⟩ := hg.entry hz
  have he : B = D := (ground_equality_value P R x z).unique (h.2.2 _ _ hB) (h'.2.2 _ _ hD)
  exact ⟨fun ha => (he ▸ hf.single ha hB : A = D).symm ▸ hD,
    fun ha => (he.symm ▸ hg.single ha hD : A = B).symm ▸ hB⟩

/-- Equal signatures give equality at each condition, by the atomic
density equation for membership in Q. -/
theorem groundRegularRealizes.eq (h : groundRegularRealizes P R Q f x)
    (h' : groundRegularRealizes P R Q f y) (ho : preorderOn P R)
    (hj : groundChildren J Q) (hf : functionOn f J) (hp : belongs p P) :
    groundForceEq P R p x y := by
  obtain ⟨_,_,_,_,hx,hQ,a,hm⟩ := h.2.1 p hp
  apply groundForceEq.of_dense ho hp
  intro q hq hqp
  obtain ⟨r,hr,hrq,s,_,_,z,hz,he⟩ := (a.2 p hp x hx Q hQ).2.mp hm q hq hqp
  have hxz := (a.forceEq_iff hr hx (a.1.child_mem hQ hz)).mpr he
  obtain ⟨A,hA,_⟩ := hf.entry ((hj z).mpr ⟨s,hz⟩)
  have hyz := (h'.2.2 z A hA r).mp ((h.2.2 z A hA r).mpr hxz)
  exact ⟨r,hr,hrq,hxz.trans hyz.symm ho⟩

/-- Every total name has an internal code. All uses of Replacement
have a membership-language formula for their graph. -/
theorem groundRegularMembers.code (hU : groundRegularMembers P R Q J C U)
    (ho : preorderOn P R) (hq : groundName P Q) (hj : groundChildren J Q)
    (hc : groundRegularCarrier P R C) (hx : groundName P x)
    (hm : ∀ p, belongs p P → groundForceMem P R p x Q) :
    ∃! f, belongs f U ∧ groundRegularRealizes P R Q f x := by
  obtain ⟨f,hf,h⟩ := ground_definable_function J C (groundEqualityValueF 0 1 2 3 4)
    ![P,R,x] (groundEqualityValue P R x) (fun _ _ => realize_groundEqualityValue _ _ _ _ _ _ _)
    (fun z _ => ground_equality_value P R x z) (by
      intro z hz A hA
      obtain ⟨s,hs⟩ := (hj z).mp hz
      exact (hc A).mpr (hA.rep ho hx (hq.child hs)).regular)
  have hf' : functionOn f J := ⟨C,hf⟩
  have hr : groundRegularRealizes P R Q f x :=
    ⟨hx,hm,fun z A hA => (h z (hf'.domain hA) A).mp hA⟩
  exact ⟨f,⟨(hU f).mpr ⟨hf,x,hr⟩,hr⟩,fun g hg =>
    hg.2.unique_code hr ⟨C,((hU g).mp hg.1).1⟩ hf'⟩

end Michael.Internal
