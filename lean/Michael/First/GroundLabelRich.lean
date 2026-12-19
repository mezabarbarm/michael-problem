module

public import Michael.First.GroundLabelTests

/-!
# Richness of the full labelling space

A free family contains every label agreeing on a fixed block and on
addresses outside the current list. Reserving a ray leaves all later
choices on disjoint cylinders. The internal relation of free positions
is a witness for every challenge, at every ground-finite length.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelLoose (w d X v P : M) : Prop :=
  ∃ b, belongs b w ∧ ∃ p, belongs p X ∧ ∀ y, belongs y X → groundLabelFree b v d p y → belongs y P

def groundLabelLooseF (w d X v P : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (belongsF (Fin.last n) w.castSucc ⊓ exQ (belongsF (Fin.last (n+1)) X.castSucc.castSucc ⊓
    allQ (impQ (belongsF (Fin.last (n+2)) (l3 X)) (impQ (groundLabelFreeF (Fin.last
    n).castSucc.castSucc (l3 v) (l3 d) (Fin.last (n+1)).castSucc (Fin.last (n+2))) (belongsF
    (Fin.last (n+2)) (l3 P))))))

theorem realize_groundLabelLoose (w d X v P : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelLooseF w d X v P).Realize env vec ↔ groundLabelLoose (vec w) (vec d) (vec X) (vec
      v) (vec P) := by
  simp only [groundLabelLooseF, groundLabelLoose, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_belongs, realize_groundLabelFree, Fin.snoc_last, Fin.snoc_castSucc]

variable {w A d X v t u s m k x y q p g b N P Q : M}

theorem groundLabelPop.independent (h : groundLabelPop w A v t u)
    (hv : groundLabelIndependent v) : groundLabelIndependent t := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := h
  exact fun i a j b ha hb => hv i a j b (ha.mono ht.2) (hb.mono ht.2)

theorem groundLabelFree.compose (h : groundLabelFree b v d p q)
    (h' : groundLabelFree b t d q y) (ht : isSubset t v) : groundLabelFree b v d p y := by
  refine ⟨fun k hk x hx => h'.1 k hk x (h.1 k hk x hx),?_⟩
  intro s k hs hn x hx
  apply h'.2 s k hs _ x (h.2 s k hs hn x hx)
  rintro ⟨i,u,hu,hus⟩
  exact hn ⟨i,u,hu.mono ht,hus⟩

variable [M ⊨ ZFC.theory]

theorem groundLabelFree.outside (hf : groundLabelFree b v d p y)
    (h : groundLabelSpace w A d X) (hy : belongs y X) :
    groundLabelOutside v d p y := by
  intro s k hs hn a c ha hc
  have hf' : functionOn y w := ⟨w,h.label hy⟩
  obtain rfl := hf'.single ha (hf.2 s k hs hn c hc)
  exact fun _ hh => hh

theorem groundLabelPop.disjoint (hpop : groundLabelPop w A v t u)
    (h : groundLabelSpace w A d X) (hv : groundLabelIndependent v)
    (hs : belongs s A) (hus : isSubset u s) : ¬ groundLabelInside t s := by
  rintro ⟨j,r,hr,hrs⟩
  obtain ⟨i,l,_,hl,hv',ht,hu⟩ := hpop
  have hj := ht.1.domain hr
  have hji : j ≠ i := fun he => ground_not_self i (he ▸ hj)
  have ha := hv j r i u (hr.mono ht.2) hu hji
  have hri := hv'.value ((hl j).mpr (.inl hj)) (hr.mono ht.2)
  have hui := hv'.value ((hl i).mpr (.inr rfl)) hu
  exact (h.nested hri hui hs hrs hus).elim ha.1 ha.2

/-- A single response on the reserved ray meets all demands even after
the labels on remaining cylinders have been changed. -/
theorem groundLabelFree.demand (hf : groundLabelFree b t d q y)
    (h : groundLabelSpace w A d X) (hy : belongs y X)
    (hpop : groundLabelPop w A v t u) (hv : groundLabelIndependent v)
    (hl : ∀ m, belongs m w → isSubset N m →
      ∃ k, groundLabelMark d u m k ∧ ¬ belongs k b)
    (hg : functionGraph g w w) (henv : ∀ m z, graphAt g m z → groundValuesBound x m z)
    (hq : ∀ m k, groundLabelTarget w d u N k m → ∀ z, graphAt g m z → graphAt q k z) :
    groundLabelDemand w d u N x y := by
  intro n hn hN
  obtain ⟨m,hm,hsm⟩ := h.1.1.2 n hn
  have hNm : isSubset N m := fun i hi => (hsm i).mpr (.inl (hN i hi))
  obtain ⟨k,hmark,_⟩ := hl m hm hNm
  obtain ⟨z,hz,hgz,_⟩ := hg.2 m hm
  have hqz := hq m k ⟨hm,hNm,hmark⟩ z hgz
  refine ⟨m,k,hsm,hmark,?_⟩
  obtain ⟨r,hr,hrk⟩ := hmark
  have hrA := h.indexDomain.domain hrk
  have hyz := hf.2 r k hrk (hpop.disjoint h hv hrA hr.2.1) z hqz
  intro i hi a c ha hc
  obtain rfl := (h.label hy).single (h.index.1.value hrA hrk) hyz hc
  exact (h.1.member_ordinal hz).1 a (henv m z hgz i a hi ha)

theorem groundLabelLoose.turn (h : groundLabelSpace w A d X)
    (hloose : groundLabelLoose w d X v P) (hpop : groundLabelPop w A v t u)
    (hv : groundLabelIndependent v) :
    ∃ p, belongs p X ∧ ∃ N, belongs N w ∧ ∀ f, belongs f X →
      ∃ x Q, groundLabelResponse w d X v P p u N f x Q ∧ isSubset Q X ∧
        groundLabelLoose w d X t Q := by
  obtain ⟨b,hb,p,hp,hall⟩ := hloose
  obtain ⟨N,hN,hl⟩ := h.late hpop.last hb
  refine ⟨p,hp,N,hN,?_⟩
  intro f hf
  obtain ⟨x,hx,hes⟩ := h.escape hf
  obtain ⟨g,hg,henv⟩ := h.envelope hx
  have hu : ∃ i, graphAt v i u := hpop.elim fun i hi => ⟨i,hi.elim fun _ h' => h'.2.2.2.2⟩
  obtain ⟨i,hi⟩ := hu
  obtain ⟨q,hq,hfree,ha⟩ := h.assign hp hg hi hl
  obtain ⟨Q,hQ⟩ := ground_separate X (groundLabelFreeF 0 1 2 3 4) ![b,t,d,q]
  have he (y : M) : belongs y Q ↔ belongs y X ∧ groundLabelFree b t d q y := by
    simp only [hQ,realize_groundLabelFree]
    rfl
  have ht : isSubset t v := hpop.elim fun _ hi => hi.elim fun _ h' => h'.2.2.2.1.2
  refine ⟨x,Q,⟨hx,hes,?_,?_⟩,fun y hy => ((he y).mp hy).1,b,hb,q,hq,
    fun y hy h' => (he y).mpr ⟨hy,h'⟩⟩
  · intro y hy
    obtain ⟨hyX,hy'⟩ := (he y).mp hy
    exact hall y hyX (hfree.compose hy' ht)
  · intro y hy
    obtain ⟨hyX,hy'⟩ := (he y).mp hy
    exact ⟨(hfree.compose hy' ht).outside h hyX,hy'.demand h hyX hpop hv hl hg henv ha⟩

theorem groundLabelLoose.test (h : groundLabelSpace w A d X)
    (hloose : groundLabelLoose w d X v P) (hv : groundFiniteSequence v A w)
    (hind : groundLabelIndependent v) (hp : isSubset P X) :
    groundLabelTest w A d X v P := by
  obtain ⟨L,hL,_⟩ := ground_sequences A h.1
  obtain ⟨B,hB⟩ := ground_powerset X
  obtain ⟨T,hT⟩ := ground_graph L B
    (groundLabelIndependentF 3 ⊓ groundLabelLooseF 0 1 2 3 4) ![w,d,X]
  simp only [BoundedFormula.realize_inf,realize_groundLabelIndependent,
    realize_groundLabelLoose] at hT
  have hf (v P : M) (hv : groundFiniteSequence v A w) (hp : isSubset P X)
      (hi : groundLabelIndependent v) (hl : groundLabelLoose w d X v P) : graphAt T v P := by
    obtain ⟨z,hz⟩ := pairCode_exists v P
    exact ⟨z,(hT z).mpr ⟨v,(hL v).mpr hv,P,(hB P).mpr hp,⟨hi,hl⟩,hz⟩,hz⟩
  refine ⟨T,?_,hf v P hv hp hind hloose⟩
  rintro a E ⟨z,hz,hpair⟩
  obtain ⟨a',_,E',_,⟨hi,hl⟩,hpair'⟩ := (hT z).mp hz
  obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
  change groundLabelLoose w d X a E at hl
  constructor
  · intro _
    obtain ⟨b,_,p,hp,hfree⟩ := hl
    exact ⟨p,hfree p hp (groundLabelFree.refl b a d p)⟩
  · intro t u hpop
    obtain ⟨p,hp,N,hN,hturn⟩ := hl.turn h hpop hi
    refine ⟨p,hp,u,hpop.last,fun _ h => h,N,hN,?_⟩
    intro f hf'
    obtain ⟨x,Q,hres,hQ,hloose⟩ := hturn f hf'
    exact ⟨x,Q,hres,hf t Q (hpop.prior h.1) hQ (hpop.independent hi) hloose⟩

theorem groundLabelSpace.rich (h : groundLabelSpace w A d X) :
    groundLabelRich w A d X X := by
  rintro v hv hi s ⟨b,hb,hs⟩ ⟨p,hp,hsp⟩ Q hQ
  refine groundLabelLoose.test h ⟨b,hb,p,hp,?_⟩ hv hi (fun _ hy => ((hQ _).mp hy).1)
  intro y hy hfree
  refine (hQ y).mpr ⟨hy,?_⟩
  intro z hz
  obtain ⟨i,hib,x,_,hpair⟩ := hs.1 z hz
  exact (graphAt_iff hpair y).mp (hfree.1 i hib x ⟨z,hsp z hz,hpair⟩)

theorem groundLabelSpace.full (h : groundLabelSpace w A d X) :
    groundLabelCondition w A d X X :=
  ⟨groundLabelClosed.full w X,h.nonempty,h.rich⟩

end Michael.Internal
