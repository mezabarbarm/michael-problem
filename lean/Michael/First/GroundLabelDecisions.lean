module

public import Michael.First.GroundLabelMaster
public import Michael.Forcing.GroundCluster
public import Michael.Forcing.GroundCapturedFunctions
public import Michael.Forcing.GroundTreeCompact

/-!
# Simultaneous decision limits at a labelling

Every labelling in a condition has a sequence of possible values whose
finite prefixes can be decided near it. The relation is closed in the
product of the label space with the product of the finite alphabets.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundValuesAllowed (R P w B W y : M) : Prop :=
  functionGraph y w B ∧ ∀ i a, graphAt y i a → ∃ r, groundDecision R P B W i r a

def groundValuesAllowedF (R P w B W y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  functionGraphF y w B ⊓ allQ (allQ (impQ (graphAtF y.castSucc.castSucc (Fin.last n).castSucc
    (Fin.last (n+1))) (exQ (groundDecisionF (l3 R) (l3 P) (l3 B) (l3 W) (Fin.last
    n).castSucc.castSucc (Fin.last (n+2)) (Fin.last (n+1)).castSucc))))

theorem realize_groundValuesAllowed (R P w B W y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundValuesAllowedF R P w B W y).Realize env vec ↔ groundValuesAllowed (vec R) (vec P) (vec
      w) (vec B) (vec W) (vec y) := by
  simp only [groundValuesAllowedF, groundValuesAllowed, allQ, impQ, exQ,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, realize_functionGraph, realize_graphAt, realize_groundDecision,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundReadsPrefix (R P B W Q m y : M) : Prop :=
  ∀ i, belongs i m → ∀ a, graphAt y i a → groundDecidedAt R P B W Q i a

def groundReadsPrefixF (R P B W Q m y : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) m.castSucc) (allQ (impQ (graphAtF y.castSucc.castSucc
    (Fin.last n).castSucc (Fin.last (n+1))) (groundDecidedAtF R.castSucc.castSucc
    P.castSucc.castSucc B.castSucc.castSucc W.castSucc.castSucc Q.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1))))))

theorem realize_groundReadsPrefix (R P B W Q m y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundReadsPrefixF R P B W Q m y).Realize env vec ↔ groundReadsPrefix (vec R) (vec P) (vec B)
      (vec W) (vec Q) (vec m) (vec y) := by
  simp only [groundReadsPrefixF, groundReadsPrefix, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_belongs, realize_graphAt, realize_groundDecidedAt,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelApprox (R P B W x m y : M) : Prop :=
  ∃ Q, graphAt R Q P ∧ (∀ z, belongs z Q → samePrefix x z m) ∧ groundReadsPrefix R P B W Q m y

def groundLabelApproxF (R P B W x m y : Fin n) : Code n :=
  exQ (graphAtF R.castSucc (Fin.last n) P.castSucc ⊓ (allQ (impQ (belongsF (Fin.last (n+1))
    (Fin.last n).castSucc) (samePrefixF x.castSucc.castSucc (Fin.last (n+1)) m.castSucc.castSucc))
    ⊓ groundReadsPrefixF R.castSucc P.castSucc B.castSucc W.castSucc (Fin.last n) m.castSucc
    y.castSucc))

theorem realize_groundLabelApprox (R P B W x m y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelApproxF R P B W x m y).Realize env vec ↔ groundLabelApprox (vec R) (vec P) (vec B)
      (vec W) (vec x) (vec m) (vec y) := by
  simp only [groundLabelApproxF, groundLabelApprox, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_graphAt, realize_belongs, realize_samePrefix, realize_groundReadsPrefix,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelReading (R P w B W x y : M) : Prop :=
  belongs x P ∧ groundValuesAllowed R P w B W y ∧ ∀ m, belongs m w → groundLabelApprox R P B W x m
    y

def groundLabelReadingF (R P w B W x y : Fin n) : Code n :=
  belongsF x P ⊓ (groundValuesAllowedF R P w B W y ⊓ allQ (impQ (belongsF (Fin.last n) w.castSucc)
    (groundLabelApproxF R.castSucc P.castSucc B.castSucc W.castSucc x.castSucc (Fin.last n)
    y.castSucc)))

theorem realize_groundLabelReading (R P w B W x y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelReadingF R P w B W x y).Realize env vec ↔ groundLabelReading (vec R) (vec P) (vec
      w) (vec B) (vec W) (vec x) (vec y) := by
  simp only [groundLabelReadingF, groundLabelReading, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs,
    realize_groundValuesAllowed, realize_groundLabelApprox, Fin.snoc_last, Fin.snoc_castSucc]

variable {w A d X D R B W P Q T x y z i j k m : M}

theorem groundReadsPrefix.trap (ho : preorderOn D R) (ht : groundDecisionTable R P w B W)
    (hr : groundReadsPrefix R P B W Q m y) (hq : graphAt R Q P)
    (hym : functionGraph y w B) (hi : belongs i w) (him : belongs i m)
    {r a : M} (hd : groundDecision R Q B W i r a) : graphAt y i a := by
  obtain ⟨b,_,hb,_⟩ := hym.2 i hi
  obtain ⟨s,hs,hb'⟩ := hr i him b hb
  have hd' : groundDecision R P B W i r a := ⟨ho.2.2 _ _ _ hd.1 hq,hd.2⟩
  exact (ht i hi).1 _ _ _ _ hb' hd'
    ⟨r,ho.2.2 _ _ _ hd.1 hs,ho.1 _ (ho.2.1 _ _ hd.1).1⟩ ▸ hb

theorem groundLabelApprox.restrict (h : groundLabelApprox R P B W x k y)
    (hm : isSubset m k) {u v : M} (hux : samePrefix u x m) (hvy : samePrefix v y m) :
    groundLabelApprox R P B W u m v := by
  obtain ⟨Q,hq,hs,hr⟩ := h
  exact ⟨Q,hq,fun z hz => hux.trans fun i hi => hs z hz i (hm i hi),
    fun i hi a ha => hr i (hm i hi) a ((hvy i hi a).mp ha)⟩

variable [M ⊨ ZFC.theory]

/-- Extend any fixed finite part of a table to a full sequence of allowed values. -/
theorem groundDecisionTable.read_prefix (ho : preorderOn D R) (hw : omegaSet w)
    (ht : groundDecisionTable R P w B W) (hq : graphAt R Q P) (hm : belongs m w) :
    ∃ T y, graphAt R T Q ∧ groundValuesAllowed R P w B W y ∧
      groundReadsPrefix R P B W T m y := by
  have hr : groundDecisionTable R Q m B W :=
    fun i hi => ht.strengthen ho hq i (hw.transitive _ hm _ hi)
  obtain ⟨T,hT,hdec⟩ := hr.finite ho (ho.2.1 _ _ hq).1 hw hm
  let φ : Code 8 := exQ (groundDecisionF 0 1 2 3 6 8 7) ⊓
    impQ (belongsF 6 4) (groundDecidedAtF 0 1 2 3 5 6 7)
  have eq (i a : M) : φ.Realize default (Fin.snoc (Fin.snoc ![R,P,B,W,m,T] i) a) ↔
      (∃ r, groundDecision R P B W i r a) ∧
        (belongs i m → groundDecidedAt R P B W T i a) := by
    simp only [φ,exQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_imp,realize_groundDecision,realize_belongs,realize_groundDecidedAt]
    rfl
  obtain ⟨y,hy,he⟩ := ground_uniformize w φ ![R,P,B,W,m,T] (by
    intro i hi
    by_cases him : belongs i m
    · obtain ⟨a,r,hr,hdec⟩ := hdec i him
      have hd : groundDecision R P B W i r a := ⟨ho.2.2 _ _ _ hdec.1 hq,hdec.2⟩
      exact ⟨a,(eq _ _).mpr ⟨⟨r,hd⟩,fun _ => ⟨r,hr,hd⟩⟩⟩
    · obtain ⟨r,a,_,hr⟩ := (ht i hi).2 Q hq
      exact ⟨a,(eq _ _).mpr ⟨⟨r,hr⟩,fun h => (him h).elim⟩⟩)
  simp only [eq] at he
  refine ⟨T,y,hT,⟨hy.bounded_by ?_,fun i a ha => (he i a ha).1⟩,
    fun i hi a ha => (he i a ha).2 hi⟩
  intro i a ha
  obtain ⟨r,hr⟩ := (he i a ha).1
  exact hr.2.1

theorem groundLabelCondition.neighborhood (h : groundLabelOrder w A d X D R)
    (hp : belongs P D) (hx : belongs x P) (hm : belongs m w) :
    ∃ Q, graphAt R Q P ∧ ∀ z, belongs z Q → samePrefix x z m := by
  have hf := h.1.label (((h.2.1 _).mp hp).1.1 x hx)
  obtain ⟨s,hs,hsx⟩ := groundFiniteSequence.restrict hf (h.1.1.transitive _ hm) hm
  obtain ⟨Q,hq,hQ⟩ := h.refine hp hs ⟨x,hx,hsx.2⟩
  refine ⟨Q,hq,?_⟩
  intro z hz i hi a
  obtain ⟨hzp,hsz⟩ := (hQ _).mp hz
  have hr : groundRestriction s z m := ⟨hsx.1,hsz⟩
  exact (hsx.at_iff ⟨w,hf⟩ hi a).symm.trans
    (hr.at_iff ⟨w,h.1.label (((h.2.1 _).mp hp).1.1 z hzp)⟩ hi a)

theorem groundLabelOrder.approx (h : groundLabelOrder w A d X D R)
    (hp : belongs P D) (ht : groundDecisionTable R P w B W)
    (hx : belongs x P) (hm : belongs m w) :
    ∃ y, groundValuesAllowed R P w B W y ∧ groundLabelApprox R P B W x m y := by
  obtain ⟨Q,hq,hs⟩ := groundLabelCondition.neighborhood h hp hx hm
  obtain ⟨T,y,hT,hy,hr⟩ := ht.read_prefix h.order.preorder h.1.1 hq hm
  exact ⟨y,hy,T,h.order.preorder.2.2 _ _ _ hT hq,
    fun z hz => hs z (((h.2.2.at_iff _ _).mp hT).2.2 z hz),hr⟩

theorem groundLabelOrder.reading (h : groundLabelOrder w A d X D R)
    (hp : belongs P D) (ht : groundDecisionTable R P w B W)
    (hfin : groundFiniteRows R P w B W) (hx : belongs x P) :
    ∃ y, groundLabelReading R P w B W x y := by
  let φ : Code 8 := groundValuesAllowedF 0 1 2 3 4 7 ⊓ groundLabelApproxF 0 1 3 4 5 6 7
  have eq (k z : M) : φ.Realize default (Fin.snoc (Fin.snoc ![R,P,w,B,W,x] k) z) ↔
      groundValuesAllowed R P w B W z ∧ groundLabelApprox R P B W x k z := by
    simp only [φ,BoundedFormula.realize_inf,realize_groundValuesAllowed,realize_groundLabelApprox]
    rfl
  obtain ⟨Y,hY,he⟩ := ground_uniformize w φ ![R,P,w,B,W,x]
    (fun k hk => by simp only [eq]; exact h.approx hp ht hx hk)
  simp only [eq] at he
  obtain ⟨y,hy,hcl⟩ := ground_cluster h.1.1 hY (fun k z hz => (he k z hz).1.1) (by
    intro i hi
    obtain ⟨V,hv,_⟩ := ground_possibilities R P B W i
    refine ⟨V,hfin i hi V hv,?_⟩
    rintro k a ⟨z,hz,ha⟩
    exact (hv a).mpr ((he k z hz).1.2 i a ha))
  refine ⟨y,hx,⟨hy,?_⟩,?_⟩
  · intro i a ha
    have hi := functionOn.domain (f := y) (A := w) ⟨B,hy⟩ ha
    obtain ⟨m,hm,hs⟩ := h.1.1.1.2 i hi
    obtain ⟨k,z,hz,_,hpre⟩ := hcl m hm
    exact (he k z hz).1.2 i a ((hpre i ((hs _).mpr (.inr rfl)) a).mp ha)
  · intro m hm
    obtain ⟨k,z,hz,hmk,hpre⟩ := hcl m hm
    exact (he k z hz).2.restrict ((h.1.1.member_ordinal (hY.domain hz)).1 _ hmk)
      (.refl _ _) hpre

theorem groundLabelReading.closed (h : groundLabelSpace w A d X)
    (hp : groundLabelClosed w X P) (hx : belongs x X) (hy : functionGraph y w B)
    (happ : ∀ m, belongs m w → ∃ u v, groundLabelReading R P w B W u v ∧
      samePrefix x u m ∧ samePrefix y v m) : groundLabelReading R P w B W x y := by
  refine ⟨hp.2 x hx ?_,⟨hy,?_⟩,?_⟩
  · rintro s ⟨m,hm,hs⟩ hsx
    obtain ⟨u,_,hu,hxu,_⟩ := happ m hm
    exact ⟨u,hu.1,hxu.symm.subset_graph hs hsx⟩
  · intro i a ha
    have hi := functionOn.domain (f := y) (A := w) ⟨B,hy⟩ ha
    obtain ⟨m,hm,hs⟩ := h.1.1.2 i hi
    obtain ⟨_,_,hu,_,hyv⟩ := happ m hm
    exact hu.2.1.2 _ _ ((hyv i ((hs _).mpr (.inr rfl)) a).mp ha)
  · intro m hm
    obtain ⟨u,v,hu,hxu,hyv⟩ := happ m hm
    exact (hu.2.2 m hm).restrict (fun _ h => h) hxu hyv

end Michael.Internal
