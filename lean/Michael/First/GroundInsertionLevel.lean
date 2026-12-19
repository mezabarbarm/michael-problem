module

public import Michael.First.GroundInsertionDiagonal

/-! # One delay for all viable records of a fixed length -/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundInsertionWindow (w a z k q : M) : Prop :=
  ∃ c, graphAt q k c ∧
    ∀ i, belongs i w → isSubset k i → isSubset i c → groundLabelBelow z i a i

def groundInsertionWindowF (w a z k q : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc
  let i := Fin.last (n+1)
  exQ (graphAtF q.castSucc k.castSucc (Fin.last n) ⊓
    allQ (impQ (belongsF i (l w)) (impQ (isSubsetF (l k) i)
      (impQ (isSubsetF i (Fin.last n).castSucc) (groundLabelBelowF (l z) i (l a) i)))))

theorem realize_groundInsertionWindow (w a z k q : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundInsertionWindowF w a z k q).Realize e v ↔
      groundInsertionWindow (v w) (v a) (v z) (v k) (v q) := by
  simp only [groundInsertionWindowF, groundInsertionWindow, exQ, allQ, impQ,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_graphAt, realize_belongs, realize_isSubset,
    realize_groundLabelBelow, Fin.snoc_last, Fin.snoc_castSucc]

def groundInsertionCase (w X A d P v a N k p q : M) : Prop :=
  groundMonPlus w q ∧ ∀ u b, pairCode p u b → functionOn u k →
    (∃ y, belongs y P ∧ groundLabelFront d a b N u y) →
    ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
      samePrefix z b k → groundInsertionWindow w a z k q →
      ∀ Q, groundLabelInserted w A d a z N P Q → groundLabelTest w A d X v Q

def groundInsertionLevel (w X A d P v a N k q : M) : Prop :=
  groundMonPlus w q ∧ ∀ z, functionGraph z w w → groundUltraMono z → groundGap w z a q →
    groundInsertionWindow w a z k q →
    ∀ Q, groundLabelInserted w A d a z N P Q → (∃ y, belongs y Q) → groundLabelTest w A d X v Q

variable [M ⊨ ZFC.theory] {w X A d P v a N k p q r u b z : M}

theorem groundInsertionWindow.lower (_hw : omegaSet w) (hk : belongs k w)
    (h : groundInsertionWindow w a z k q)
    (hr : functionGraph r w w) (hle : groundLabelBelow r k q k) :
    groundInsertionWindow w a z k r := by
  obtain ⟨c,hc,hwin⟩ := h
  obtain ⟨t,_,ht,_⟩ := hr.2 _ hk
  exact ⟨t,ht,fun i hi hki hit => hwin i hi hki (fun j hj => hle _ _ ht hc _ (hit _ hj))⟩

theorem groundLabelCondition.insertion_case (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (hv : groundFiniteSequence v A w)
    (hi : groundLabelIndependent v) (ha : functionGraph a w w)
    (hk : belongs k w) (hu : belongs u A) (hp : pairCode p u b) (N : M) :
    ∃ q, groundInsertionCase w X A d P v a N k p q := by
  obtain ⟨g,hg,_⟩ := ground_monotone_envelope L.1 ha
  by_cases hc : functionOn u k ∧ ∃ y, belongs y P ∧ groundLabelFront d a b N u y
  · obtain ⟨q,J,hq,hJ,hrec⟩ := H.insertion_record L hv hi ha hu hk hc.1 hc.2
    obtain ⟨r,hr,hrq,hrJ⟩ := ground_insertion_envelope L.1 hq.1 hJ
    refine ⟨r,hr,?_⟩
    intro u' b' hp' _ _ z hz hm hgap he hwin
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    obtain ⟨c,hc',hw⟩ := hwin
    apply hrec z hz hm (hgap.shorten_delay L.1 hr.1 hq.1 hrq) he
    exact fun i hi hik hiJ => hw i hi hik
      (fun j hj => hrJ _ _ hc' _ ((L.1.member_ordinal hJ).1 _ hiJ _ hj))
  · refine ⟨g,hg,?_⟩
    intro u' b' hp' hu' hposs
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    exact (hc ⟨hu',hposs⟩).elim

/-- At a gap starting at k, a nondecreasing z has a prefix of length k
in the finite set of functions from k to a(k)+1. -/
theorem groundInsertionWindow.prefix (hw : omegaSet w) (hk : belongs k w)
    (hq : groundMonPlus w q) (hz : functionGraph z w w) (hm : groundUltraMono z)
    (h : groundInsertionWindow w a z k q) {j m : M}
    (hjw : belongs j w) (hj : graphAt a k j) (hjm : isSuccessor j m) :
    ∃ b, functionGraph b k m ∧ samePrefix z b k := by
  obtain ⟨c,hc,hwin⟩ := h
  obtain ⟨t,_,ht,_⟩ := hz.2 _ hk
  have htj := hwin k hk (fun _ => id) (hq.2.2 _ _ hc) _ _ ht hj
  obtain ⟨b,hb,hsub⟩ := ground_graph_restrict z k m (by
    intro i hi
    obtain ⟨l,hl,hli,_⟩ := hz.2 _ (hw.transitive _ hk _ hi)
    exact ⟨l,(hjm _).mpr (((hw.member_ordinal hl).subset_iff_le (hw.member_ordinal hjw)).mp
      (fun x hx => htj _ (hm _ _ _ _ hi hli ht _ hx))),hli⟩)
    (fun _ hi _ _ => hz.single (hw.transitive _ hk _ hi))
  have hres : groundRestriction b z k := ⟨⟨m,hb⟩,hsub⟩
  exact ⟨b,hb,fun _ hi _ => (hres.at_iff ⟨w,hz⟩ hi _).symm⟩

set_option maxHeartbeats 1500000 in
theorem groundLabelCondition.insertion_level (L : groundLabelSpace w A d X)
    (H : groundLabelCondition w A d X P) (hv : groundFiniteSequence v A w)
    (hi : groundLabelIndependent v) (ha : functionGraph a w w)
    (hk : belongs k w) (N : M) : ∃ q, groundInsertionLevel w X A d P v a N k q := by
  obtain ⟨j,hj,hj',_⟩ := ha.2 _ hk
  obtain ⟨m,hm,hjm⟩ := L.1.1.2 _ hj
  obtain ⟨T,hT,_⟩ := ground_short_words A k
  obtain ⟨B,hB,_⟩ := ground_functions k m
  obtain ⟨D,hD,_⟩ := ground_product T B
  have hfin := groundFinite.product L.1 (hT.finite L hk)
    (hB.finite L.1 (groundFinite.omega_member hm) hk) hD
  let φ : Code 11 := groundMonPlusF 0 10 ⊓ allQ (allQ (impQ (pairCodeF 9 11 12)
    (impQ (functionOnF 11 8) (impQ (exQ (belongsF 13 4 ⊓ groundLabelFrontF 3 6 12 7 11 13))
    (allQ (impQ (functionGraphF 13 0 0) (impQ (groundUltraMonoF 13) (impQ (groundGapF 0 13 6 10)
    (impQ (samePrefixF 13 12 8) (impQ (groundInsertionWindowF 0 6 13 8 10)
    (allQ (impQ (groundLabelInsertedF 0 2 3 6 13 7 4 14) (groundLabelTestF 0 2 3 1 5 14)))))))))))))
  have eqv (p r : M) : φ.Realize default
      (Fin.snoc (Fin.snoc ![w,X,A,d,P,v,a,N,k] p) r) ↔ groundInsertionCase w X A d P v a N k p r := by
    simp only [φ, groundInsertionCase, allQ, exQ, impQ, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_groundMonPlus, realize_pairCode, realize_functionOn, realize_belongs,
      realize_groundLabelFront, realize_functionGraph, realize_groundUltraMono, realize_groundGap,
      realize_samePrefix, realize_groundInsertionWindow, realize_groundLabelInserted, realize_groundLabelTest]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize D φ ![w,X,A,d,P,v,a,N,k] (by
    intro p hp
    obtain ⟨u,hu,b,_,hp⟩ := (hD p).mp hp
    obtain ⟨r,hr⟩ := H.insertion_case L hv hi ha hk ((hT _).mp hu).1 hp N
    exact ⟨r,(eqv p r).mpr hr⟩)
  simp only [eqv] at he
  obtain ⟨q,hq,hf⟩ := ground_insertion_finite L.1 hfin hF (fun _ _ h => (he _ _ h).1.1)
  refine ⟨q,hq,?_⟩
  rintro z hz hmono hgap hwin Q hQ ⟨y,hy⟩
  obtain ⟨hyp,hins⟩ := (hQ _).mp hy
  obtain ⟨u,hu,hku,hfront⟩ := hins _ hk
  obtain ⟨b,hb,hpre⟩ := hwin.prefix L.1 hk hq hz hmono hj hj' hjm
  obtain ⟨p,hp⟩ := pairCode_exists u b
  have hpD := (hD p).mpr ⟨u,(hT u).mpr ⟨hu,k,hku,fun _ => id⟩,b,(hB b).mpr hb,hp⟩
  obtain ⟨r,hr,_⟩ := hF.entry hpD
  have hr' := he _ _ hr
  have hle := hf _ _ hr
  refine hr'.2 _ _ hp hku ⟨y,hyp,?_⟩ z hz hmono (hgap.shorten_delay L.1 hq.1 hr'.1.1 hle)
    hpre (hwin.lower L.1 hk hr'.1.1 (hle k)) Q hQ
  intro i hdom hni s hs
  obtain ⟨g,hg⟩ := hdom
  have hik := hku.domain hg
  rcases hfront i ⟨g,hg⟩ hni s hs with h|⟨c,hc,h⟩
  · exact .inl fun x t hx => h x t ((hpre _ hik _).mpr hx)
  · exact .inr ⟨c,hc,fun x t hx => h x t ((hpre _ hik _).mpr hx)⟩

end Michael.Internal

