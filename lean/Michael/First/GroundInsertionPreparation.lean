module

public import Michael.First.GroundInsertionBranch
public import Michael.First.GroundLabelSelective
public import Michael.First.GroundLabelPassAnalytic
public import Michael.First.GroundLabelTestRules

/-!
# Insertion at the last address of an internal ordered test

Apply branch selection to the *analytic* set of admissible demands for
the last address.  The result fixes a ray, a threshold and a delay before
the target is known.  After that choice, witnesses still pass the
entire remaining internal test.  No claim of richness of the new set
is made here.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]

/-- At coordinate i the target is covered by the parameter or the label
at the mark coding the prefix of length i+1 of the chosen ray. -/
def groundInsertionAlong (w d r J a z y : M) : Prop :=
  ∀ i, belongs i w → isSubset J i →
    ∃ m k, isSuccessor i m ∧ groundLabelMark d r m k ∧
      (groundLabelBelow z i a i ∨ groundLabelBelow z i y k)

variable [M ⊨ ZFC.theory] {w X A d P v t u a : M}

set_option maxHeartbeats 800000 in
theorem groundLabelTest.insertion_last (L : groundLabelSpace w A d X)
    (hP : groundLabelClosed w X P) (hv : groundLabelTest w A d X v P)
    (ht : groundFiniteSequence t A w) (hpop : groundLabelPop w A v t u)
    (ha : functionGraph a w w) :
    ∃ q J r, groundMonPlus w q ∧ belongs J w ∧ belongs r A ∧ isSubset u r ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        ∃ Q, isSubset Q P ∧ groundLabelTest w A d X t Q ∧
          ∀ y, belongs y Q → groundInsertionAlong w d r J a z y := by
  obtain ⟨h,_,r,hr,hur,N,hN,hall⟩ := (groundLabelTest.step L.1 hpop hP.1).mp hv
  obtain ⟨D,hD⟩ := ground_baire_levels w X
  let φ : Code 9 := exQ (exQ (pairCodeF 8 9 10 ⊓ groundLabelRestrictedF 0 1 2 3 4 5 6 7 9))
  obtain ⟨R,hR⟩ := ground_definable_ternary X X X φ ![P,w,d,v,h,r,N]
    (fun x y _ => groundLabelRestricted P w d v h r N x y) (by
      intro b c
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_pairCode,realize_groundLabelRestricted]
      rfl)
  have htrial : groundLabelTrial w X X D R := by
    intro x hx y z hy hz hnear
    refine (hR _ _ _).mpr ⟨hx,hy,hz,hP.approx hy ?_,groundLabelConstraint.closed L ?_⟩
    · intro m hm
      obtain ⟨x',y',_,_,_,_,he,_,hyy,_⟩ := hnear _ hm
      exact ⟨y',((hR _ _ _).mp he).2.2.2.1,hyy⟩
    · intro m hm
      obtain ⟨x',y',_,_,_,_,he,hxx,hyy,_⟩ := hnear _ hm
      exact ⟨h,x',y',((hR _ _ _).mp he).2.2.2.2,.refl _ _,((hD.at_iff _ _ _).mp hxx).2.2.2,hyy⟩
  obtain ⟨G,hG,hpass⟩ := L.analytic ht X D R hD.levels htrial
  let ψ : Code 3 := exQ (exQ (pairCodeF 2 3 4 ⊓ graphAtF 0 3 4))
  obtain ⟨B,hB⟩ := ground_definable_ternary w X X ψ ![G] (fun _ x y => graphAt G x y) (by
    intro b c
    simp only [ψ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_pairCode,realize_graphAt]
    rfl)
  obtain ⟨e,he,_⟩ := L.1.1.1
  have hcl : groundLabelSectionClosed w X B e := by
    intro x y hx hy hnear
    refine (hB _ _ _).mpr ⟨he,hx,hy,hG _ hx _ hy ?_⟩
    intro m hm
    obtain ⟨s,t,hs,ht,hst,hxs,hyt⟩ := hnear _ hm
    exact ⟨s,t,hs,ht,((hB _ _ _).mp hst).2.2.2,(hD.at_iff _ _ _).mpr ⟨hx,hm,hs,hxs⟩,hyt⟩
  have hlarge : groundLabelLarge w X B e := by
    intro f hf
    obtain ⟨x,Q,⟨hx,hesc,hsub,hcon⟩,hQ⟩ := hall _ hf
    have hp : groundLabelPass w A d X t R x := by
      refine ⟨Q,hQ,fun y hy => ?_⟩
      have hy' := hP.1 _ (hsub _ hy)
      exact ⟨hy',x,hx,(hR _ _ _).mpr ⟨hx,hy',hx,hsub _ hy,hcon _ hy⟩⟩
    obtain ⟨y,hy,hxy⟩ := (hpass x hx).mp hp
    exact ⟨x,y,hx,hy,(hB _ _ _).mpr ⟨he,hx,hy,hxy⟩,hesc⟩
  obtain ⟨q,K,hq,hK,hbranch⟩ := hlarge.insertion_branch L.1 L.labels hcl ha
  obtain ⟨J,hJ,hKJ,hNJ⟩ := L.1.bound_step hK hN
  refine ⟨q,J,r,hq,hJ,hr,hur,fun z hz hm hg => ?_⟩
  obtain ⟨x,y,hx,hy,hxy,hbound⟩ := hbranch _ hz hm hg
  obtain ⟨Q,hQ,hs⟩ := (hpass _ hx).mpr ⟨y,hy,((hB _ _ _).mp hxy).2.2.2⟩
  have aux (s : M) (hs' : belongs s Q) : groundLabelRestricted P w d v h r N x s := by
    obtain ⟨_,_,_,h⟩ := hs s hs'
    exact ((hR _ _ _).mp h).2.2.2
  refine ⟨Q,fun _ e => (aux _ e).1,hQ,fun s hs' i hi hji => ?_⟩
  exact hbound.transfer L.1 (L.label hx) (aux s hs').2.2 i hi
    (fun _ e => hji _ (hKJ _ e)) (fun _ e => hji _ ((L.1.member_ordinal hJ).1 _ hNJ _ e))

/-- On a condition, one can prescribe the initial address of the ray. -/
theorem groundLabelCondition.insertion_point (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (hu : belongs u A)
    (ha : functionGraph a w w) :
    ∃ q J r, groundMonPlus w q ∧ belongs J w ∧ belongs r A ∧ isSubset u r ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        ∃ y, belongs y P ∧ groundInsertionAlong w d r J a z y := by
  obtain ⟨e,he,he0⟩ := L.1.1.1
  obtain ⟨i,hi,hsi⟩ := L.1.1.2 e he
  have h0 : functionGraph e e A := ⟨fun p hp => (he0 _ hp).elim, fun j hj => (he0 _ hj).elim⟩
  obtain ⟨v,hv,_,hu'⟩ := ground_append_function hsi h0 hu
  have hvf : functionOn v i := ⟨A,hv⟩
  have hind : groundLabelIndependent v := by
    intro j y k x hj hk hne
    have eq (l : M) (hl : belongs l i) : l = e := ((hsi _).mp hl).resolve_left (he0 l)
    exact (hne ((eq _ (hvf.domain hj)).trans (eq _ (hvf.domain hk)).symm)).elim
  have ht := H.2.2.all L.1 H.2.1 ⟨i,hi,hv⟩ hind
  obtain ⟨q,J,r,hq,hJ,hr,hur,hins⟩ := ht.insertion_last L H.1 ⟨e,he,h0⟩
    (groundLabelPop.single he0 hsi hi hv hu') ha
  refine ⟨q,J,r,hq,hJ,hr,hur,fun z hz hm hg => ?_⟩
  obtain ⟨Q,hsub,hQ,hgood⟩ := hins z hz hm hg
  obtain ⟨y,hy⟩ := (groundLabelTest.empty he0).mp hQ
  exact ⟨y,hsub _ hy,hgood _ hy⟩

end Michael.Internal

