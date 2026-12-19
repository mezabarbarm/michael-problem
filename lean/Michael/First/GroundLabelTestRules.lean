module

public import Michael.First.GroundLabelFront
public import Michael.Iteration.Iterand

/-!
# Test monotonicity under shrinking cylinders, and separativity

Induction on the length of a request list takes place in the model.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

/-- Each address of v extends the corresponding address of t. -/
def groundLabelRefines (v t : M) : Prop :=
  ∀ i u, graphAt v i u → ∃ a, graphAt t i a ∧ isSubset a u

def groundLabelRefinesF (v t : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (allQ (impQ (graphAtF v.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (exQ
    (graphAtF (l3 t) (Fin.last n).castSucc.castSucc (Fin.last (n+2)) ⊓ isSubsetF (Fin.last (n+2))
    (Fin.last (n+1)).castSucc))))

theorem realize_groundLabelRefines (v t : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRefinesF v t).Realize env vec ↔ groundLabelRefines (vec v) (vec t) := by
  simp only [groundLabelRefinesF, groundLabelRefines, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_graphAt, realize_isSubset, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelTestLaws (w A d X k : M) : Prop :=
  ∀ v, functionGraph v k A → ∀ P, isSubset P X → groundLabelTest w A d X v P → (∃ y, belongs y P)
    ∧ ∀ t, functionGraph t k A → groundLabelRefines v t → groundLabelTest w A d X t P

def groundLabelTestLawsF (w A d X k : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (functionGraphF (Fin.last n) k.castSucc A.castSucc) (allQ (impQ (isSubsetF (Fin.last
    (n+1)) X.castSucc.castSucc) (impQ (groundLabelTestF w.castSucc.castSucc A.castSucc.castSucc
    d.castSucc.castSucc X.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) ((exQ
    (belongsF (Fin.last (n+2)) (Fin.last (n+1)).castSucc) ⊓ allQ (impQ (functionGraphF (Fin.last
    (n+2)) (l3 k) (l3 A)) (impQ (groundLabelRefinesF (Fin.last n).castSucc.castSucc (Fin.last
    (n+2))) (groundLabelTestF (l3 w) (l3 A) (l3 d) (l3 X) (Fin.last (n+2)) (Fin.last
    (n+1)).castSucc)))))))))

theorem realize_groundLabelTestLaws (w A d X k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTestLawsF w A d X k).Realize env vec ↔ groundLabelTestLaws (vec w) (vec A) (vec d)
      (vec X) (vec k) := by
  simp only [groundLabelTestLawsF, groundLabelTestLaws, allQ, impQ, exQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_functionGraph, realize_isSubset, realize_groundLabelTest,
    realize_belongs, realize_groundLabelRefines, Fin.snoc_last, Fin.snoc_castSucc]

variable {w A d X D R P Q v t u a s b i j k : M}

theorem groundLabelRefines.inside (hr : groundLabelRefines v t) (hi : groundLabelInside v s) :
    groundLabelInside t s := by
  obtain ⟨i,u,hu,hs⟩ := hi
  obtain ⟨a,ha,hau⟩ := hr i u hu
  exact ⟨i,a,ha,fun z hz => hs z (hau z hz)⟩

theorem groundLabelRefines.outside (hr : groundLabelRefines v t) {y : M}
    (hb : groundLabelOutside v d b y) : groundLabelOutside t d b y :=
  fun s k hs hn => hb s k hs (fun hi => hn (hr.inside hi))

theorem groundLabelRich.all (hw : omegaSet w) (hp : groundLabelRich w A d X P)
    (hne : ∃ y, belongs y P) (hv : groundFiniteSequence v A w)
    (hi : groundLabelIndependent v) : groundLabelTest w A d X v P := by
  obtain ⟨e,hew,he⟩ := hw.1.1
  have emp (y : M) : isSubset e y := fun z hz => (he z hz).elim
  have hs : groundFiniteSequence e w w :=
    ⟨e,hew,fun x hx => (he x hx).elim,fun x hx => (he x hx).elim⟩
  obtain ⟨y,hy⟩ := hne
  exact hp v hv hi e hs ⟨y,hy,emp y⟩ P fun _ => ⟨fun h => ⟨h,emp _⟩,And.left⟩

theorem groundLabelPop.single (he : isEmptySet t)
    (ho : isSuccessor t i) (hi : belongs i w) (hv : functionGraph v i A)
    (hu : graphAt v t u) : groundLabelPop w A v t u := by
  exact ⟨t,i,hi,ho,hv,⟨⟨A,fun z hz => (he z hz).elim,fun j hj => (he j hj).elim⟩,
    fun z hz => (he z hz).elim⟩,hu⟩

variable [M ⊨ ZFC.theory]

theorem groundLabelOrder.separative (h : groundLabelOrder w A d X D R) :
    separativeOn D R := by
  intro P Q hp hq hn
  have hns : ¬ isSubset P Q := fun hsub => hn ((h.2.2.at_iff _ _).mpr ⟨hp,hq,hsub⟩)
  unfold isSubset at hns
  push Not at hns
  obtain ⟨x,hxp,hxq⟩ := hns
  have hxx := ((h.2.1 P).mp hp).1.1 x hxp
  have hmiss := mt (((h.2.1 Q).mp hq).1.2 x hxx) hxq
  push Not at hmiss
  obtain ⟨s,hs,hsx,hmiss⟩ := hmiss
  obtain ⟨V,hv,hv'⟩ := h.refine hp hs ⟨x,hxp,hsx⟩
  refine ⟨V,((h.2.2.at_iff _ _).mp hv).1,hv,fun W hw hWV hWQ => ?_⟩
  obtain ⟨y,hy⟩ := ((h.2.1 W).mp hw).2.1
  exact hmiss ⟨y,((h.2.2.at_iff W Q).mp hWQ).2.2 _ hy,
    ((hv' _).mp (((h.2.2.at_iff W V).mp hWV).2.2 _ hy)).2⟩

theorem groundLabelPop.decompose (hw : omegaSet w) (hi : belongs i w)
    (hs : isSuccessor i j) (hv : functionGraph v j A) :
    ∃ t u, functionGraph t i A ∧ groundRestriction t v i ∧ graphAt v i u ∧
      groundLabelPop w A v t u := by
  obtain ⟨l,hl,hl'⟩ := hw.1.2 i hi
  obtain rfl := extensionality (fun z => (hs z).trans (hl' z).symm)
  obtain ⟨u,_,hu,_⟩ := hv.2 i ((hs i).mpr (.inr rfl))
  obtain ⟨t,⟨k,_,ht⟩,hr⟩ := groundFiniteSequence.restrict hv
    (show isSubset i j from fun x hx => (hs x).mpr (.inl hx)) hi
  obtain ⟨_,ht'⟩ := hr.1
  obtain rfl := ht'.domain_unique ht
  exact ⟨t,u,ht,hr,hu,i,j,hl,hs,hv,hr,hu⟩

theorem groundLabelSpace.test_laws (h : groundLabelSpace w A d X) (hk : belongs k w) :
    groundLabelTestLaws w A d X k := by
  have ind := ground_omega_induction h.1 (groundLabelTestLawsF 0 1 2 3 4) ![w,A,d,X]
  simp only [realize_groundLabelTestLaws] at ind
  apply ind _ _ k hk
  · intro i hi v hv P _ ht
    have empty (v : M) (hv : functionGraph v i A) : isEmptySet v := by
      intro p hp
      obtain ⟨x,hx,_,_,_⟩ := hv.1 p hp
      exact hi x hx
    have hne := (groundLabelTest.empty (empty _ hv)).mp ht
    exact ⟨hne,fun t hf _ => (groundLabelTest.empty (empty _ hf)).mpr hne⟩
  · intro i hi ih j hs v hv P hp ht
    obtain ⟨v',u,hv',hvv',hu,hpop⟩ := groundLabelPop.decompose h.1 hi hs hv
    obtain ⟨b,hb,r,hr,hur,N,hN,win⟩ := (groundLabelTest.step h.1 hpop hp).mp ht
    constructor
    · obtain ⟨x,Q,hx,hq⟩ := win b hb
      have hqp := hx.2.2.1
      obtain ⟨y,hy⟩ := (ih v' hv' Q (fun y hy => hp _ (hqp _ hy)) hq).1
      exact ⟨y,hqp _ hy⟩
    · intro t hf href
      obtain ⟨t',a,ht',htt',ha,hpop'⟩ := groundLabelPop.decompose h.1 hi hs hf
      obtain ⟨a',ha',hau⟩ := href i u hu
      obtain rfl := hf.single ((hs i).mpr (.inr rfl)) ha ha'
      have sub : groundLabelRefines v' t' := by
        intro l z hz
        obtain ⟨z',hz',hle⟩ := href l z (hz.mono hvv'.2)
        exact ⟨z',(htt'.at_iff ⟨A,hf⟩ (hvv'.1.domain hz) z').mpr hz',hle⟩
      apply (groundLabelTest.step h.1 hpop' hp).mpr
      refine ⟨b,hb,r,hr,fun z hz => hur z (hau z hz),N,hN,?_⟩
      intro f hfx
      obtain ⟨x,Q,⟨hx,hes,hqp,hout⟩,hq⟩ := win f hfx
      exact ⟨x,Q,⟨hx,hes,hqp,fun y hy =>
        ⟨href.outside (hout y hy).1,(hout y hy).2⟩⟩,
        (ih v' hv' Q (fun y hy => hp _ (hqp _ hy)) hq).2 t' ht' sub⟩

theorem groundLabelTest.nonempty (h : groundLabelSpace w A d X)
    (hv : groundFiniteSequence v A w) (hp : isSubset P X) (ht : groundLabelTest w A d X v P) :
    ∃ y, belongs y P := by
  obtain ⟨k,hk,hv⟩ := hv
  exact (h.test_laws hk v hv P hp ht).1

theorem groundLabelTest.refines (h : groundLabelSpace w A d X)
    (hk : belongs k w) (hv : functionGraph v k A) (hf : functionGraph t k A)
    (hr : groundLabelRefines v t) (hp : isSubset P X) (ht : groundLabelTest w A d X v P) :
    groundLabelTest w A d X t P :=
  (h.test_laws hk v hv P hp ht).2 t hf hr

end Michael.Internal
