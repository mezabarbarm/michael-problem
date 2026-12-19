module

public import Michael.First.GroundLabelPaintedPass

/-!
# Restricting a closed reading relation by a sequence of packets

The parameters are a response to the current demand and a code
for a slalom on the remaining demands. Varying both parameters
preserves closedness of the restricted relation.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelRestricted (Q w d v h r N x y : M) : Prop :=
  belongs y Q ∧ groundLabelConstraint w d v h r N x y

def groundLabelRestrictedF (Q w d v h r N x y : Fin n) : Code n :=
  belongsF y Q ⊓ groundLabelConstraintF w d v h r N x y

theorem realize_groundLabelRestricted (Q w d v h r N x y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRestrictedF Q w d v h r N x y).Realize env vec ↔ groundLabelRestricted (vec Q)
      (vec w) (vec d) (vec v) (vec h) (vec r) (vec N) (vec x) (vec y) := by
  simp only [groundLabelRestrictedF, groundLabelRestricted, BoundedFormula.realize_inf,
    realize_belongs, realize_groundLabelConstraint]

def groundLabelFit (X R p C I y z : M) : Prop :=
  belongs z X ∧ atomLookup R p y z ∧ ∃ t, graphAt C z t ∧ groundSlalomCovers I t

def groundLabelFitF (X R p C I y z : Fin n) : Code n :=
  belongsF z X ⊓ (atomLookupF R p y z ⊓ exQ (graphAtF C.castSucc z.castSucc (Fin.last n) ⊓
    groundSlalomCoversF I.castSucc (Fin.last n)))

theorem realize_groundLabelFit (X R p C I y z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelFitF X R p C I y z).Realize env vec ↔ groundLabelFit (vec X) (vec R) (vec p) (vec
      C) (vec I) (vec y) (vec z) := by
  simp only [groundLabelFitF, groundLabelFit, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_belongs, realize_atomLookup, realize_graphAt,
    realize_groundSlalomCovers, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelPacketRead (X Q w d v h r N R p C F b y z : M) : Prop :=
  ∃ x a I, pairCode b x a ∧ graphAt F a I ∧ groundLabelRestricted Q w d v h r N x y ∧
    groundLabelFit X R p C I y z

def groundLabelPacketReadF (X Q w d v h r N R p C F b y z : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (exQ (exQ (pairCodeF (l3 b) (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc ⊓
    (graphAtF (l3 F) (Fin.last (n+1)).castSucc (Fin.last (n+2)) ⊓ (groundLabelRestrictedF (l3 Q)
    (l3 w) (l3 d) (l3 v) (l3 h) (l3 r) (l3 N) (Fin.last n).castSucc.castSucc (l3 y) ⊓
    groundLabelFitF (l3 X) (l3 R) (l3 p) (l3 C) (Fin.last (n+2)) (l3 y) (l3 z))))))

theorem realize_groundLabelPacketRead (X Q w d v h r N R p C F b y z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPacketReadF X Q w d v h r N R p C F b y z).Realize env vec ↔ groundLabelPacketRead
      (vec X) (vec Q) (vec w) (vec d) (vec v) (vec h) (vec r) (vec N) (vec R) (vec p) (vec C) (vec
      F) (vec b) (vec y) (vec z) := by
  simp only [groundLabelPacketReadF, groundLabelPacketRead, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_pairCode, realize_graphAt, realize_groundLabelRestricted,
    realize_groundLabelFit, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelTotal (X R p Q : M) : Prop :=
  ∀ x, belongs x Q → ∃ z, belongs z X ∧ atomLookup R p x z

def groundLabelTotalF (X R p Q : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) Q.castSucc) (exQ (belongsF (Fin.last (n+1))
    X.castSucc.castSucc ⊓ atomLookupF R.castSucc.castSucc p.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1)))))

theorem realize_groundLabelTotal (X R p Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelTotalF X R p Q).Realize env vec ↔ groundLabelTotal (vec X) (vec R) (vec p) (vec Q)
      := by
  simp only [groundLabelTotalF, groundLabelTotal, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_atomLookup, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelSlim (w A d X R p C Q v I : M) : Prop :=
  ∃ U, groundLabelTest w A d X v U ∧ ∀ y, belongs y U → belongs y Q ∧ ∃ z, groundLabelFit X R p C
    I y z

def groundLabelSlimF (w A d X R p C Q v I : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (groundLabelTestF w.castSucc A.castSucc d.castSucc X.castSucc v.castSucc (Fin.last n) ⊓ allQ
    (impQ (belongsF (Fin.last (n+1)) (Fin.last n).castSucc) ((belongsF (Fin.last (n+1))
    Q.castSucc.castSucc ⊓ exQ (groundLabelFitF (l3 X) (l3 R) (l3 p) (l3 C) (l3 I) (Fin.last
    (n+1)).castSucc (Fin.last (n+2)))))))

theorem realize_groundLabelSlim (w A d X R p C Q v I : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelSlimF w A d X R p C Q v I).Realize env vec ↔ groundLabelSlim (vec w) (vec A) (vec
      d) (vec X) (vec R) (vec p) (vec C) (vec Q) (vec v) (vec I) := by
  simp only [groundLabelSlimF, groundLabelSlim, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_groundLabelTest, realize_belongs, realize_groundLabelFit, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelSelective (w A d X R p C v : M) : Prop :=
  ∀ Q, groundLabelClosed w X Q → groundLabelTotal X R p Q → groundLabelTest w A d X v Q → ∀ g,
    groundWidth w g → ∃ I, groundSlalom w g I ∧ groundLabelSlim w A d X R p C Q v I

def groundLabelSelectiveF (w A d X R p C v : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (groundLabelClosedF w.castSucc X.castSucc (Fin.last n)) (impQ (groundLabelTotalF
    X.castSucc R.castSucc p.castSucc (Fin.last n)) (impQ (groundLabelTestF w.castSucc A.castSucc
    d.castSucc X.castSucc v.castSucc (Fin.last n)) (allQ (impQ (groundWidthF w.castSucc.castSucc
    (Fin.last (n+1))) (exQ (groundSlalomF (l3 w) (Fin.last (n+1)).castSucc (Fin.last (n+2)) ⊓
    groundLabelSlimF (l3 w) (l3 A) (l3 d) (l3 X) (l3 R) (l3 p) (l3 C) (Fin.last
    n).castSucc.castSucc (l3 v) (Fin.last (n+2)))))))))

theorem realize_groundLabelSelective (w A d X R p C v : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelSelectiveF w A d X R p C v).Realize env vec ↔ groundLabelSelective (vec w) (vec A)
      (vec d) (vec X) (vec R) (vec p) (vec C) (vec v) := by
  simp only [groundLabelSelectiveF, groundLabelSelective, allQ, impQ, exQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLabelClosed, realize_groundLabelTotal,
    realize_groundLabelTest, realize_groundWidth, realize_groundSlalom, realize_groundLabelSlim,
    Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X A d Q B E C P K F D Y H R p v h r N x y S z I : M}

theorem groundLabelClosed.approx (h : groundLabelClosed w X Q) (hx : belongs x X)
    (ha : ∀ m, belongs m w → ∃ y, belongs y Q ∧ samePrefix x y m) : belongs x Q := by
  apply h.2 x hx
  rintro s ⟨m,hm,hs⟩ hsx
  obtain ⟨y,hy,hxy⟩ := ha m hm
  exact ⟨y,hy,hxy.symm.subset_graph hs hsx⟩

theorem groundLabelClosed.restricted (L : groundLabelSpace w A d X)
    (hQ : groundLabelClosed w X Q) (v h r N x : M) :
    ∃ V, groundLabelClosed w X V ∧
      ∀ y, belongs y V ↔ groundLabelRestricted Q w d v h r N x y := by
  obtain ⟨V,hV⟩ := ground_separate Q
    (groundLabelConstraintF 0 1 2 3 4 5 6 7) ![w,d,v,h,r,N,x]
  simp only [realize_groundLabelConstraint] at hV
  change ∀ y, belongs y V ↔ groundLabelRestricted Q w d v h r N x y at hV
  have hvq : isSubset V Q := fun _ h => ((hV _).mp h).1
  refine ⟨V,⟨fun _ h => hQ.1 _ (hvq _ h),?_⟩,hV⟩
  intro y hy hhit
  refine (hV y).mpr ⟨hQ.2 y hy ?_,groundLabelConstraint.closed L ?_⟩
  · intro s hs hsy
    obtain ⟨z,hz,hsz⟩ := hhit _ hs hsy
    exact ⟨z,hvq _ hz,hsz⟩
  · intro m hm
    obtain ⟨s,hs,hsy⟩ := groundFiniteSequence.restrict (L.label hy)
      (L.1.transitive _ hm) hm
    obtain ⟨z,hz,hsz⟩ := hhit _ hs hsy.2
    have hsz' : groundRestriction s z m := ⟨hsy.1,hsz⟩
    have hzX := hQ.1 _ (hvq _ hz)
    exact ⟨h,x,z,((hV _).mp hz).2,.refl _ _,.refl _ _,fun i hi a =>
      (hsy.at_iff ⟨w,L.label hy⟩ hi a).symm.trans (hsz'.at_iff ⟨w,L.label hzX⟩ hi a)⟩

theorem groundLabelColors.fit_closed (hw : omegaSet w)
    (hC : groundLabelColors w X B E C) (hF : groundLabelColors w X P K F)
    (hR : groundLabelSectionClosed w X R p)
    {a : M} (hy : belongs y X) (hz : belongs z X)
    (hI : graphAt F a I)
    (happ : ∀ m, belongs m w → ∃ a' y' z' I', belongs y' X ∧ graphAt F a' I' ∧
      groundLabelFit X R p C I' y' z' ∧ samePrefix a a' m ∧ samePrefix y y' m ∧ samePrefix z z' m) :
    groundLabelFit X R p C I y z := by
  obtain ⟨t,ht,_⟩ := hC.graph.entry hz
  refine ⟨hz,hR _ _ hy hz ?_,t,ht,?_⟩
  · intro m hm
    obtain ⟨_,y',z',_,hy',_,hf,_,hs⟩ := happ m hm
    exact ⟨y',z',hy',hf.1,hf.2.1,hs⟩
  · intro i u V hu hV
    have hi := functionOn.domain (f := t) (A := w) ⟨B,(hC.word _ _ ht).1⟩ hu
    obtain ⟨m,hm,him⟩ := hw.1.2 _ hi
    have him' := (him i).mpr (.inr rfl)
    obtain ⟨_,_,_,_,_,hI',⟨_,_,_,ht',hc⟩,haa,_,hzz⟩ := happ m hm
    exact hc _ _ _ ((hC.same _ _ _ _ _ hzz ht ht' i him' u).mp hu)
      ((hF.same _ _ _ _ _ haa hI hI' i him' V).mp hV)

theorem groundLabelColors.packet_trial (L : groundLabelSpace w A d X)
    (hD : groundBaireLevels w X D) (hY : groundLabelProduct w X D X Y H)
    (hC : groundLabelColors w X B E C) (hF : groundLabelColors w X P K F)
    (hR : groundLabelSectionClosed w X R p) (hQ : groundLabelClosed w X Q)
    (v h r N : M) :
    ∃ S, groundLabelTrial w X Y H S ∧ ∀ b y z, atomLookup S b y z ↔
      belongs b Y ∧ belongs y X ∧ belongs z X ∧ groundLabelPacketRead X Q w d v h r N R p C F b y z := by
  let φ : Code 14 := exQ (exQ (pairCodeF 13 14 15 ⊓
    groundLabelPacketReadF 0 1 2 3 4 5 6 7 8 9 10 11 12 14 15))
  obtain ⟨S,hS⟩ := ground_definable_ternary Y X X φ ![X,Q,w,d,v,h,r,N,R,p,C,F]
    (groundLabelPacketRead X Q w d v h r N R p C F) (by
      intro a b
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_pairCode,realize_groundLabelPacketRead]
      rfl)
  refine ⟨S,?_,hS⟩
  intro b hb y z hy hz hnear
  obtain ⟨x,_,a,ha,hxa⟩ := (hY.product b).mp hb
  obtain ⟨I,hI,_⟩ := hF.graph.entry ha
  have app (m : M) (hm : belongs m w) :
      ∃ x' a' y' z' I', belongs y' X ∧ graphAt F a' I' ∧
        groundLabelRestricted Q w d v h r N x' y' ∧ groundLabelFit X R p C I' y' z' ∧
        samePrefix x x' m ∧ samePrefix a a' m ∧ samePrefix y y' m ∧ samePrefix z z' m := by
    obtain ⟨b',y',z',hb',hy',_,hs,hbb,hyy,hzz⟩ := hnear _ hm
    obtain ⟨_,_,_,x',a',I',hxa',hf,hq,hfit⟩ := (hS _ _ _).mp hs
    obtain ⟨hxx,haa⟩ := (hY.near _ _ _ _ _ _ _ hb hb' hxa hxa' hm).mp hbb
    exact ⟨x',a',y',z',I',hy',hf,hq,hfit,((hD.at_iff _ _ _).mp hxx).2.2.2,haa,hyy,hzz⟩
  refine (hS _ _ _).mpr ⟨hb,hy,hz,x,a,I,hxa,hI,
    ⟨hQ.approx hy ?_,groundLabelConstraint.closed L ?_⟩,
    hC.fit_closed L.1 hF hR hy hz hI ?_⟩
  · intro m hm
    obtain ⟨_,_,y',_,_,_,_,hq,_,_,_,hyy,_⟩ := app m hm
    exact ⟨y',hq.1,hyy⟩
  · intro m hm
    obtain ⟨x',_,y',_,_,_,_,hq,_,hxx,_,hyy,_⟩ := app m hm
    exact ⟨h,x',y',hq.2,.refl _ _,hxx,hyy⟩
  · intro m hm
    obtain ⟨_,a',y',z',I',hy',hf,_,hfit,_,hs⟩ := app m hm
    exact ⟨a',y',z',I',hy',hf,hfit,hs⟩

end Michael.Internal
