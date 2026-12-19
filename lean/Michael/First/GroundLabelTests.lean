module

public import Michael.First.GroundLabelRays

/-!
# Ordered tests for internal families of labellings

The last entry of a finite sequence is the next request. Winning is
witnessed by an internal relation on requests and families, closed under
answers. A universal such relation gives the exact one-step equations,
including sequences of nonstandard finite length.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelPop (w A v t u : M) : Prop :=
  ∃ i j, belongs j w ∧ isSuccessor i j ∧ functionGraph v j A ∧ groundRestriction t v i ∧ graphAt v
    i u

def groundLabelPopF (w A v t u : Fin n) : Code n :=
  exQ (exQ (belongsF (Fin.last (n+1)) w.castSucc.castSucc ⊓ (isSuccessorF (Fin.last n).castSucc
    (Fin.last (n+1)) ⊓ (functionGraphF v.castSucc.castSucc (Fin.last (n+1)) A.castSucc.castSucc ⊓
    (groundRestrictionF t.castSucc.castSucc v.castSucc.castSucc (Fin.last n).castSucc ⊓ graphAtF
    v.castSucc.castSucc (Fin.last n).castSucc u.castSucc.castSucc)))))

theorem realize_groundLabelPop (w A v t u : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPopF w A v t u).Realize env vec ↔ groundLabelPop (vec w) (vec A) (vec v) (vec t)
      (vec u) := by
  simp only [groundLabelPopF, groundLabelPop, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_belongs, realize_isSuccessor, realize_functionGraph,
    realize_groundRestriction, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelResponse (w d X v P h r N f x Q : M) : Prop :=
  belongs x X ∧ groundLabelEscapes x f w ∧ isSubset Q P ∧ ∀ y, belongs y Q → groundLabelOutside v
    d h y ∧ groundLabelDemand w d r N x y

def groundLabelResponseF (w d X v P h r N f x Q : Fin n) : Code n :=
  belongsF x X ⊓ (groundLabelEscapesF x f w ⊓ (isSubsetF Q P ⊓ allQ (impQ (belongsF (Fin.last n)
    Q.castSucc) ((groundLabelOutsideF v.castSucc d.castSucc h.castSucc (Fin.last n) ⊓
    groundLabelDemandF w.castSucc d.castSucc r.castSucc N.castSucc x.castSucc (Fin.last n))))))

theorem realize_groundLabelResponse (w d X v P h r N f x Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelResponseF w d X v P h r N f x Q).Realize env vec ↔ groundLabelResponse (vec w)
      (vec d) (vec X) (vec v) (vec P) (vec h) (vec r) (vec N) (vec f) (vec x) (vec Q) := by
  simp only [groundLabelResponseF, groundLabelResponse, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs,
    realize_groundLabelEscapes, realize_isSubset, realize_groundLabelOutside,
    realize_groundLabelDemand, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelTurn (w A d X T v P t u : M) : Prop :=
  ∃ h, belongs h X ∧ ∃ r, belongs r A ∧ isSubset u r ∧ ∃ N, belongs N w ∧ ∀ f, belongs f X → ∃ x
    Q, groundLabelResponse w d X v P h r N f x Q ∧ graphAt T t Q

def groundLabelTurnF (w A d X T v P t u : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  let l6 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  exQ (belongsF (Fin.last n) X.castSucc ⊓ exQ (belongsF (Fin.last (n+1)) A.castSucc.castSucc ⊓
    (isSubsetF u.castSucc.castSucc (Fin.last (n+1)) ⊓ exQ (belongsF (Fin.last (n+2)) (l3 w) ⊓ allQ
    (impQ (belongsF (Fin.last (n+3)) (l4 X)) (exQ (exQ (groundLabelResponseF (l6 w) (l6 d) (l6 X)
    (l6 v) (l6 P) (l5 (Fin.last n)) (l4 (Fin.last (n+1))) (l3 (Fin.last (n+2))) (Fin.last
    (n+3)).castSucc.castSucc (Fin.last (n+4)).castSucc (Fin.last (n+5)) ⊓ graphAtF (l6 T) (l6 t)
    (Fin.last (n+5))))))))))

theorem realize_groundLabelTurn (w A d X T v P t u : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTurnF w A d X T v P t u).Realize env vec ↔ groundLabelTurn (vec w) (vec A) (vec d)
      (vec X) (vec T) (vec v) (vec P) (vec t) (vec u) := by
  simp only [groundLabelTurnF, groundLabelTurn, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_belongs, realize_isSubset, realize_groundLabelResponse, realize_graphAt,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelNode (w A d X T v P : M) : Prop :=
  (isEmptySet v → ∃ y, belongs y P) ∧ ∀ t u, groundLabelPop w A v t u → groundLabelTurn w A d X T
    v P t u

def groundLabelNodeF (w A d X T v P : Fin n) : Code n :=
  impQ (isEmptySetF v) (exQ (belongsF (Fin.last n) P.castSucc)) ⊓ allQ (allQ (impQ
    (groundLabelPopF w.castSucc.castSucc A.castSucc.castSucc v.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1))) (groundLabelTurnF w.castSucc.castSucc A.castSucc.castSucc
    d.castSucc.castSucc X.castSucc.castSucc T.castSucc.castSucc v.castSucc.castSucc
    P.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundLabelNode (w A d X T v P : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelNodeF w A d X T v P).Realize env vec ↔ groundLabelNode (vec w) (vec A) (vec d)
      (vec X) (vec T) (vec v) (vec P) := by
  simp only [groundLabelNodeF, groundLabelNode, impQ, exQ, allQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    realize_isEmptySet, realize_belongs, realize_groundLabelPop, realize_groundLabelTurn,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelTable (w A d X T : M) : Prop :=
  ∀ v P, graphAt T v P → groundLabelNode w A d X T v P

def groundLabelTableF (w A d X T : Fin n) : Code n :=
  allQ (allQ (impQ (graphAtF T.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundLabelNodeF w.castSucc.castSucc A.castSucc.castSucc d.castSucc.castSucc
    X.castSucc.castSucc T.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundLabelTable (w A d X T : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTableF w A d X T).Realize env vec ↔ groundLabelTable (vec w) (vec A) (vec d) (vec
      X) (vec T) := by
  simp only [groundLabelTableF, groundLabelTable, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_graphAt, realize_groundLabelNode, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelTest (w A d X v P : M) : Prop :=
  ∃ T, groundLabelTable w A d X T ∧ graphAt T v P

def groundLabelTestF (w A d X v P : Fin n) : Code n :=
  exQ (groundLabelTableF w.castSucc A.castSucc d.castSucc X.castSucc (Fin.last n) ⊓ graphAtF
    (Fin.last n) v.castSucc P.castSucc)

theorem realize_groundLabelTest (w A d X v P : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTestF w A d X v P).Realize env vec ↔ groundLabelTest (vec w) (vec A) (vec d) (vec
      X) (vec v) (vec P) := by
  simp only [groundLabelTestF, groundLabelTest, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLabelTable, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelRich (w A d X P : M) : Prop :=
  ∀ v, groundFiniteSequence v A w → groundLabelIndependent v → ∀ s, groundFiniteSequence s w w →
    groundLabelHits P s → ∀ Q, groundLabelSlice P s Q → groundLabelTest w A d X v Q

def groundLabelRichF (w A d X P : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (groundFiniteSequenceF (Fin.last n) A.castSucc w.castSucc) (impQ
    (groundLabelIndependentF (Fin.last n)) (allQ (impQ (groundFiniteSequenceF (Fin.last (n+1))
    w.castSucc.castSucc w.castSucc.castSucc) (impQ (groundLabelHitsF P.castSucc.castSucc (Fin.last
    (n+1))) (allQ (impQ (groundLabelSliceF (l3 P) (Fin.last (n+1)).castSucc (Fin.last (n+2)))
    (groundLabelTestF (l3 w) (l3 A) (l3 d) (l3 X) (Fin.last n).castSucc.castSucc (Fin.last
    (n+2))))))))))

theorem realize_groundLabelRich (w A d X P : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRichF w A d X P).Realize env vec ↔ groundLabelRich (vec w) (vec A) (vec d) (vec X)
      (vec P) := by
  simp only [groundLabelRichF, groundLabelRich, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_groundFiniteSequence, realize_groundLabelIndependent,
    realize_groundLabelHits, realize_groundLabelSlice, realize_groundLabelTest, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelCondition (w A d X P : M) : Prop :=
  groundLabelClosed w X P ∧ (∃ y, belongs y P) ∧ groundLabelRich w A d X P

def groundLabelConditionF (w A d X P : Fin n) : Code n :=
  groundLabelClosedF w X P ⊓ (exQ (belongsF (Fin.last n) P.castSucc) ⊓ groundLabelRichF w A d X P)

theorem realize_groundLabelCondition (w A d X P : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelConditionF w A d X P).Realize env vec ↔ groundLabelCondition (vec w) (vec A) (vec
      d) (vec X) (vec P) := by
  simp only [groundLabelConditionF, groundLabelCondition, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_groundLabelClosed, realize_belongs,
    realize_groundLabelRich, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelCarrier (w A d X D : M) : Prop :=
  ∀ P, belongs P D ↔ groundLabelCondition w A d X P

def groundLabelCarrierF (w A d X D : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc) (groundLabelConditionF w.castSucc A.castSucc
    d.castSucc X.castSucc (Fin.last n)))

theorem realize_groundLabelCarrier (w A d X D : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelCarrierF w A d X D).Realize env vec ↔ groundLabelCarrier (vec w) (vec A) (vec d)
      (vec X) (vec D) := by
  simp only [groundLabelCarrierF, groundLabelCarrier, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_belongs, realize_groundLabelCondition, Fin.snoc_last,
    Fin.snoc_castSucc]

variable {w A d X v t u T U P Q D : M}

theorem groundLabelResponse.mono {h r N f x E : M}
    (hres : groundLabelResponse w d X v P h r N f x E) (hp : isSubset P Q) :
    groundLabelResponse w d X v Q h r N f x E :=
  ⟨hres.1,hres.2.1,fun y hy => hp y (hres.2.2.1 y hy),hres.2.2.2⟩

theorem groundLabelNode.mono (h : groundLabelNode w A d X T v P)
    (hp : isSubset P Q) (ht : ∀ t E, isSubset E P → graphAt T t E → graphAt U t E) :
    groundLabelNode w A d X U v Q := by
  constructor
  · intro he
    obtain ⟨y,hy⟩ := h.1 he
    exact ⟨y,hp y hy⟩
  · intro t u hpop
    obtain ⟨b,hb,r,hr,hur,N,hN,h⟩ := h.2 t u hpop
    refine ⟨b,hb,r,hr,hur,N,hN,?_⟩
    intro f hf
    obtain ⟨x,E,hx,he⟩ := h f hf
    exact ⟨x,E,hx.mono hp,ht t E hx.2.2.1 he⟩

theorem groundLabelPop.last (h : groundLabelPop w A v t u) : belongs u A := by
  obtain ⟨i,j,_,hs,hv,_,hu⟩ := h
  exact hv.value ((hs i).mpr (.inr rfl)) hu

theorem groundLabelTest.node (h : groundLabelTest w A d X v P) :
    ∃ T, groundLabelTable w A d X T ∧ groundLabelNode w A d X T v P :=
  h.elim fun T h => ⟨T,h.1,h.1 v P h.2⟩

variable [M ⊨ ZFC.theory]

theorem groundLabelPop.prior (h : groundLabelPop w A v t u) (hw : omegaSet w) :
    groundFiniteSequence t A w := by
  obtain ⟨i,j,hj,hs,hv,ht,_⟩ := h
  have hi := hw.transitive j hj i ((hs i).mpr (.inr rfl))
  obtain ⟨s,hs',hsv⟩ := groundFiniteSequence.restrict hv
    (show isSubset i j from fun a ha => (hs a).mpr (.inl ha)) hi
  exact hsv.unique ⟨A,hv⟩ ht ▸ hs'

/-- Add one successful position to the internal witness relation. -/
theorem groundLabelTable.add (hT : groundLabelTable w A d X T)
    (h : groundLabelNode w A d X T v P) : groundLabelTest w A d X v P := by
  obtain ⟨z,hz⟩ := pairCode_exists v P
  obtain ⟨S,hs⟩ := doubleton_exists z z
  obtain ⟨U,hu⟩ := ground_union₂ T S
  have ht : isSubset T U := fun a ha => (hu a).mpr (.inl ha)
  refine ⟨U,?_,z,(hu z).mpr (.inr ((hs z).mpr (.inl rfl))),hz⟩
  rintro a B ⟨y,hy,hpair⟩
  have hn : groundLabelNode w A d X T a B := by
    rcases (hu y).mp hy with hy | hy
    · exact hT a B ⟨y,hy,hpair⟩
    · obtain rfl := (singleton_iff.mpr hs y).mp hy
      obtain ⟨rfl,rfl⟩ := hpair.inj hz
      exact h
  exact hn.mono (fun _ hx => hx) (fun _ _ _ he => he.mono ht)

theorem groundLabelTest.mono (h : groundLabelTest w A d X v P) (hp : isSubset P Q) :
    groundLabelTest w A d X v Q := by
  obtain ⟨T,hT,hn⟩ := h.node
  exact hT.add (hn.mono hp (fun _ _ _ he => he))

theorem groundLabelTest.empty (he : isEmptySet v) :
    groundLabelTest w A d X v P ↔ ∃ y, belongs y P := by
  constructor
  · intro h
    obtain ⟨_,_,hn⟩ := h.node
    exact hn.1 he
  · intro h
    have ht : groundLabelTable w A d X v := by
      rintro a B ⟨z,hz,_⟩
      exact (he z hz).elim
    refine ht.add ⟨fun _ => h,?_⟩
    rintro t u ⟨_,_,_,_,_,_,z,hz,_⟩
    exact (he z hz).elim

/-- One internal relation collects the winning positions of all finite
lengths. Branches from different challenges may use different witnesses. -/
theorem ground_label_tests (hw : omegaSet w) (A d X : M) :
    ∃ T, groundLabelTable w A d X T ∧ ∀ v P, graphAt T v P ↔
      groundFiniteSequence v A w ∧ isSubset P X ∧ groundLabelTest w A d X v P := by
  obtain ⟨L,hL,_⟩ := ground_sequences A hw
  obtain ⟨B,hB⟩ := ground_powerset X
  obtain ⟨T,hT⟩ := ground_graph L B (groundLabelTestF 0 1 2 3 4 5) ![w,A,d,X]
  simp only [realize_groundLabelTest] at hT
  have ht (v P : M) : graphAt T v P ↔
      groundFiniteSequence v A w ∧ isSubset P X ∧ groundLabelTest w A d X v P := by
    constructor
    · rintro ⟨z,hz,hpair⟩
      obtain ⟨a,ha,E,he,h,hpair'⟩ := (hT z).mp hz
      obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
      exact ⟨(hL v).mp ha,(hB P).mp he,h⟩
    · rintro ⟨hv,hp,h⟩
      obtain ⟨z,hz⟩ := pairCode_exists v P
      exact ⟨z,(hT z).mpr ⟨v,(hL v).mpr hv,P,(hB P).mpr hp,h,hz⟩,hz⟩
  refine ⟨T,?_,ht⟩
  intro v P hvp
  obtain ⟨_,hp,U,hU,hu⟩ := (ht v P).mp hvp
  have hn := hU v P hu
  refine ⟨hn.1,?_⟩
  intro t u hpop
  obtain ⟨b,hb,r,hr,hur,N,hN,h⟩ := hn.2 t u hpop
  refine ⟨b,hb,r,hr,hur,N,hN,?_⟩
  intro f hf
  obtain ⟨x,E,hx,he⟩ := h f hf
  exact ⟨x,E,hx,(ht t E).mpr ⟨hpop.prior hw,fun y hy => hp y (hx.2.2.1 y hy),U,hU,he⟩⟩

theorem groundLabelPop.unique {s a : M} (h : groundLabelPop w A v t u)
    (h' : groundLabelPop w A v s a) (hw : omegaSet w) : t = s ∧ u = a := by
  obtain ⟨i,j,hj,hs,hv,ht,hu⟩ := h
  obtain ⟨k,l,_,hs',hv',ht',hu'⟩ := h'
  obtain rfl := hv.domain_unique hv'
  have hi := hw.member_ordinal hj
  obtain rfl := hs.injective (hi.member ((hs i).mpr (.inr rfl)))
    (hi.member ((hs' k).mpr (.inr rfl))) hs'
  exact ⟨ht.unique ⟨A,hv⟩ ht',hv.single ((hs i).mpr (.inr rfl)) hu hu'⟩

/-- The ordered recursion equation. The fixed ray is chosen before the
arbitrary challenge f. The response x and next family may depend on f. -/
theorem groundLabelTest.step (hw : omegaSet w) (hpop : groundLabelPop w A v t u)
    (hp : isSubset P X) :
    groundLabelTest w A d X v P ↔
      ∃ h, belongs h X ∧ ∃ r, belongs r A ∧ isSubset u r ∧ ∃ N, belongs N w ∧
        ∀ f, belongs f X → ∃ x Q, groundLabelResponse w d X v P h r N f x Q ∧
          groundLabelTest w A d X t Q := by
  constructor
  · intro hv
    obtain ⟨T,hT,hn⟩ := hv.node
    obtain ⟨b,hb,r,hr,hur,N,hN,h⟩ := hn.2 t u hpop
    refine ⟨b,hb,r,hr,hur,N,hN,?_⟩
    intro f hf
    obtain ⟨x,E,hx,he⟩ := h f hf
    exact ⟨x,E,hx,T,hT,he⟩
  · rintro ⟨b,hb,r,hr,hur,N,hN,h⟩
    obtain ⟨T,hT,ht⟩ := ground_label_tests hw A d X
    refine hT.add ⟨?_,?_⟩
    · intro he
      obtain ⟨_,_,_,_,_,_,z,hz,_⟩ := hpop
      exact (he z hz).elim
    · intro t' u' hpop'
      obtain ⟨rfl,rfl⟩ := hpop.unique hpop' hw
      refine ⟨b,hb,r,hr,hur,N,hN,?_⟩
      intro f hf
      obtain ⟨x,E,hx,he⟩ := h f hf
      exact ⟨x,E,hx,(ht t E).mpr ⟨hpop.prior hw,fun y hy => hp y (hx.2.2.1 y hy),he⟩⟩

end Michael.Internal
