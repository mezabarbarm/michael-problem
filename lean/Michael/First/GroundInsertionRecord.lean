module

public import Michael.First.GroundInsertionPreparation
public import Michael.First.GroundLabelFront
public import Michael.First.GroundLabelSide

/-!
# A finite record for insertion in every internal test

A condition and an arbitrary internally finite independent test are given.
Reserve an additional binary address and apply the analytic preparation.
This gives nonempty closed intersections passing the original test.

The final, finite-record version fixes the desired starting coordinate N
in advance.  It uses a finite front, one window on which the parameter
dominates the target, and a prepared tail. The delay still depends on
the record; the simultaneous diagonalization is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w X A d P Q s u t v a b z y r J N k : M}

/-- Put the prescribed three intervals together.  Only one internal
finite word is required at a time; no external branch is chosen. -/
theorem groundInsertionAlong.front (L : groundLabelSpace w A d X)
    (h : groundInsertionAlong w d r J a z y)
    (hr : belongs r A) (hu : functionOn u k) (hur : isSubset u r)
    (hk : belongs k w) (hJ : belongs J w)
    (hb : groundLabelFront d a b N u y) (he : samePrefix z b k)
    (hwin : ∀ i, belongs i w → isSubset N i → isSubset k i → belongs i J → groundLabelBelow z i a i) :
    groundLabelInsert w A d a z N y := by
  intro n hn
  obtain ⟨l,hl,hlr⟩ := L.address hr
  obtain ⟨m,hm,hlm,hnm⟩ := L.1.bound_step hl hn
  obtain ⟨_,R,hR,hd⟩ := L.mark hr hlr hm hlm
  obtain ⟨_,_,B,_,_,_,hA⟩ := L.2.1
  obtain ⟨m',_,hm'⟩ := (hA R).mp (L.indexDomain.domain hd)
  have hmf := hR.1
  obtain ⟨_,hh⟩ := hR.1
  obtain rfl := hh.domain_unique hm'
  obtain ⟨p,hp,hp'⟩ := groundFiniteSequence.restrict hm' ((L.1.member_ordinal hm).1 n hnm) hn
  refine ⟨p,(hA p).mpr hp,hp'.1,?_⟩
  rintro i ⟨j,hij⟩ hNi s ⟨l',hl',hs⟩
  have hi := L.1.transitive _ hn _ (hp'.1.domain hij)
  have hsr := hs.trans hp'
  by_cases hik : belongs i k
  · have hle : isSubset l' k := by
      intro c hc
      rcases (hl' c).mp hc with hc|rfl
      · exact (L.1.member_ordinal hk).1 _ hik c hc
      · exact hik
    have hs' := hsr.nested (show groundRestriction u R k from
      ⟨hu,fun e he => hR.2.1 _ (hur e he)⟩) hmf hle
    obtain ⟨c,hc,_⟩ := hu.entry hik
    rcases hb i ⟨c,hc⟩ hNi s ⟨l',hl',hs'⟩ with h1 | ⟨f,hf,h2⟩
    · exact .inl fun g m hg hm => h1 g m ((he _ hik _).mp hg) hm
    · exact .inr ⟨f,hf,fun g m hg hm => h2 g m ((he _ hik _).mp hg) hm⟩
  have hki : isSubset k i := by
    apply ((L.1.member_ordinal hk).subset_iff_le (L.1.member_ordinal hi)).mpr
    rcases ground_ordinal_compare (L.1.member_ordinal hk) (L.1.member_ordinal hi) with e|e|e
    · exact .inl e
    · exact .inr e
    · exact (hik e).elim
  by_cases hiJ : belongs i J
  · exact .inl (hwin i hi hNi hki hiJ)
  have hji : isSubset J i := by
    apply ((L.1.member_ordinal hJ).subset_iff_le (L.1.member_ordinal hi)).mpr
    rcases ground_ordinal_compare (L.1.member_ordinal hJ) (L.1.member_ordinal hi) with e|e|e
    · exact .inl e
    · exact .inr e
    · exact (hiJ e).elim
  obtain ⟨f,c,hf,⟨S,hS,hSc⟩,hcov⟩ := h _ hi hji
  obtain rfl := hl'.unique hf
  have hsRay : groundLabelRay s r l' := by
    refine ⟨hsr.1,?_,fun i x hx => hR.2.2 i x (hx.mono hsr.2)⟩
    have hle : isSubset l l' := by
      intro j hj
      obtain ⟨x,hx,_⟩ := hlr.entry hj
      exact hS.1.domain (hx.mono hS.2.1)
    exact (show groundRestriction r R l from ⟨hlr,hR.2.1⟩).nested hsr hmf hle |>.2
  obtain rfl := hsRay.unique hS
  exact hcov.imp_right fun h => ⟨c,hSc,h⟩

/-- Choosing the ray does not consume any of the original addresses. -/
theorem groundLabelCondition.insertion_at (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (hv : groundFiniteSequence v A w)
    (hi : groundLabelIndependent v) (hu : belongs u A) (ha : functionGraph a w w) :
    ∃ q J r, groundMonPlus w q ∧ belongs J w ∧ belongs r A ∧ isSubset u r ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        ∃ Q, isSubset Q P ∧ groundLabelTest w A d X v Q ∧
          ∀ y, belongs y Q → groundInsertionAlong w d r J a z y := by
  obtain ⟨k,hk,hv⟩ := hv
  obtain ⟨c,t,hc,huc,ht,href,hind,ha'⟩ := L.reserve hu hk hv hi
  obtain ⟨V,hV,hVi,hpop⟩ := L.add_reserved hc hk ht hind ha'
  have htest := H.2.2.all L.1 H.2.1 hV hVi
  obtain ⟨q,J,r,hq,hJ,hr,hcr,hins⟩ := htest.insertion_last L H.1 ⟨k,hk,ht⟩ hpop ha
  refine ⟨q,J,r,hq,hJ,hr,fun i e => hcr _ (huc _ e),fun z hz hm hg => ?_⟩
  obtain ⟨Q,hsub,hQ,hgood⟩ := hins z hz hm hg
  exact ⟨Q,hsub,hQ.refines L hk ht hv href (fun _ e => H.1.1 _ (hsub _ e)),hgood⟩

/-- A closed nonempty intersection passing the prescribed test. Here the
threshold is chosen along with the delay, not imposed in advance. -/
theorem groundLabelCondition.insertion_test (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (hv : groundFiniteSequence v A w)
    (hi : groundLabelIndependent v) (ha : functionGraph a w w) :
    ∃ q J, groundMonPlus w q ∧ belongs J w ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        ∃ Q, groundLabelInserted w A d a z J P Q ∧ groundLabelClosed w X Q ∧
          (∃ y, belongs y Q) ∧ groundLabelTest w A d X v Q := by
  obtain ⟨e,hew,he⟩ := L.1.1.1
  obtain ⟨_,_,B,_,_,_,hA⟩ := L.2.1
  obtain ⟨q,J,r,hq,hJ,hr,her,hins⟩ :=
    H.insertion_at L hv hi (hA.empty L.1 he) ha
  refine ⟨q,J,hq,hJ,fun z hz hm hg => ?_⟩
  obtain ⟨U,hsub,hU,hgood⟩ := hins z hz hm hg
  obtain ⟨Q,hQ,_⟩ := ground_label_inserted w A d a z J P
  have hUQ : isSubset U Q := by
    intro y hy
    refine (hQ _).mpr ⟨hsub _ hy,(hgood _ hy).front L hr ?_ her hew hJ
      (b := z) ?_ (.refl _ _) ?_⟩
    · exact ⟨B,fun _ h => (he _ h).elim,fun _ h => (he _ h).elim⟩
    · rintro i ⟨b,c,hc,_⟩
      exact (he _ hc).elim
    · intro i _ hji _ hi
      exact (ground_not_self i (hji _ hi)).elim
  have hc := hQ.closed L H.1
  exact ⟨Q,hQ,hc,(hU.mono hUQ).nonempty L hv hc.1,hU.mono hUQ⟩

/-- A finite record.  The front of length k for b must be possible in P.
The parameters q and J are chosen before z; N is prescribed. -/
theorem groundLabelCondition.insertion_record (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (hv : groundFiniteSequence v A w)
    (hi : groundLabelIndependent v) (ha : functionGraph a w w)
    (hu : belongs u A) (hk : belongs k w) (hku : functionOn u k)
    (hposs : ∃ y, belongs y P ∧ groundLabelFront d a b N u y) :
    ∃ q J, groundMonPlus w q ∧ belongs J w ∧
      ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
        samePrefix z b k →
        (∀ i, belongs i w → isSubset k i → belongs i J → groundLabelBelow z i a i) →
        ∀ Q, groundLabelInserted w A d a z N P Q → groundLabelTest w A d X v Q := by
  obtain ⟨V,hV,_⟩ := ground_label_front_set X d a b N u
  obtain ⟨W,hW,_⟩ := ground_intersection_set P V
  obtain ⟨hwc,hwr⟩ := hV.restrict L hu H.1 H.2.2 hW
  obtain ⟨y,hy,hf⟩ := hposs
  have H' : groundLabelCondition w A d X W :=
    ⟨hwc,⟨y,(hW y).mpr ⟨hy,(hV y).mpr ⟨H.1.1 _ hy,hf⟩⟩⟩,hwr⟩
  obtain ⟨q,J,r,hq,hJ,hr,hur,hins⟩ := H'.insertion_at L hv hi hu ha
  refine ⟨q,J,hq,hJ,fun z hz hm hg he hwin Q hQ => ?_⟩
  obtain ⟨T,hsub,hT,hgood⟩ := hins z hz hm hg
  apply hT.mono
  intro f hf
  obtain ⟨hfp,hfv⟩ := (hW _).mp (hsub _ hf)
  exact (hQ _).mpr ⟨hfp,(hgood _ hf).front L hr hku hur hk hJ ((hV _).mp hfv).2 he (fun i e _ => hwin i e)⟩

end Michael.Internal

