module

public import Michael.First.GroundLabelOpening

/-!
# Closed continuations of a parameterized ordered test

For each extra demand, first adjoin a code for its opening move,
then adjoin the real responding to the challenge. The remaining
relation stays closed, including in both new parameters.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelPass (w A d X v R p : M) : Prop :=
  ∃ Q, groundLabelTest w A d X v Q ∧ ∀ x, belongs x Q → belongs x X ∧ ∃ z, belongs z X ∧
    atomLookup R p x z

def groundLabelPassF (w A d X v R p : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (groundLabelTestF w.castSucc A.castSucc d.castSucc X.castSucc v.castSucc (Fin.last n) ⊓ allQ
    (impQ (belongsF (Fin.last (n+1)) (Fin.last n).castSucc) ((belongsF (Fin.last (n+1))
    X.castSucc.castSucc ⊓ exQ (belongsF (Fin.last (n+2)) (l3 X) ⊓ atomLookupF (l3 R) (l3 p)
    (Fin.last (n+1)).castSucc (Fin.last (n+2)))))))

theorem realize_groundLabelPass (w A d X v R p : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPassF w A d X v R p).Realize env vec ↔ groundLabelPass (vec w) (vec A) (vec d)
      (vec X) (vec v) (vec R) (vec p) := by
  simp only [groundLabelPassF, groundLabelPass, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_groundLabelTest, realize_belongs, realize_atomLookup, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelPassAnalytic (w A d X v : M) : Prop :=
  ∀ Y D R, groundLabelLevels w Y D → groundLabelTrial w X Y D R → ∃ G, groundLabelWitness w X Y D
    G ∧ ∀ p, belongs p Y → (groundLabelPass w A d X v R p ↔ ∃ z, belongs z X ∧ graphAt G p z)

def groundLabelPassAnalyticF (w A d X v : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  let l6 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  allQ (allQ (allQ (impQ (groundLabelLevelsF (l3 w) (Fin.last n).castSucc.castSucc (Fin.last
    (n+1)).castSucc) (impQ (groundLabelTrialF (l3 w) (l3 X) (Fin.last n).castSucc.castSucc
    (Fin.last (n+1)).castSucc (Fin.last (n+2))) (exQ (groundLabelWitnessF (l4 w) (l4 X) (l3
    (Fin.last n)) (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+3)) ⊓ allQ (impQ (belongsF
    (Fin.last (n+4)) (l4 (Fin.last n))) (iffQ (groundLabelPassF (l5 w) (l5 A) (l5 d) (l5 X) (l5 v)
    (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+4))) (exQ (belongsF (Fin.last (n+5)) (l6 X) ⊓
    graphAtF (Fin.last (n+3)).castSucc.castSucc (Fin.last (n+4)).castSucc (Fin.last
    (n+5))))))))))))

theorem realize_groundLabelPassAnalytic (w A d X v : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelPassAnalyticF w A d X v).Realize env vec ↔ groundLabelPassAnalytic (vec w) (vec A)
      (vec d) (vec X) (vec v) := by
  simp only [groundLabelPassAnalyticF, groundLabelPassAnalytic, allQ, impQ, exQ, iffQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_iff, realize_groundLabelLevels,
    realize_groundLabelTrial, realize_groundLabelWitness, realize_belongs,
    realize_groundLabelPass, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelContinues (w d X v R P G Y Z S : M) : Prop :=
  ∀ a b p c x y z h r N, belongs a Z → belongs p Y → belongs y X → belongs z X →
    pairCode a b x → pairCode b p c → groundLabelMove X P G c h r N →
    (atomLookup S a y z ↔ atomLookup R p y z ∧ groundLabelConstraint w d v h r N x y)

variable [M ⊨ ZFC.theory] {w X A d Y D Z H W F u P G c h r N v t x y R S p : M}

theorem groundLabelOpening.continuation (L : groundLabelSpace w A d X)
    (ho : groundLabelOpening w X A u P G)
    (hd : groundLabelLevels w Y D) (hR : groundLabelTrial w X Y D R)
    (hZ : groundLabelProduct w Y D X Z H) (hW : groundLabelProduct w Z H X W F) (v : M) :
    ∃ S, groundLabelTrial w X W F S ∧ groundLabelContinues w d X v R P G Y W S := by
  let φ : Code 9 :=
    exQ (exQ (pairCodeF 8 9 10 ⊓ groundLabelContinuationF 0 1 2 3 4 5 6 7 9 10))
  obtain ⟨S,hS⟩ := ground_definable_ternary W X X φ ![w,X,d,v,R,P,G]
    (groundLabelContinuation w X d v R P G) (by
      intro a b
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_pairCode,
        realize_groundLabelContinuation]
      rfl)
  have hc : groundLabelContinues w d X v R P G Y W S := by
    intro a b p c x y z h r N ha _ hy hz ha' hb' hmove
    refine (hS a y z).trans ⟨?_,fun ⟨hr,hd⟩ =>
      ⟨ha,hy,hz,b,x,p,c,ha',hb',hr,h,r,N,hmove,hd⟩⟩
    rintro ⟨_,_,_,_,_,_,_,ha'',hb'',hr,_,_,_,hmove',hd⟩
    obtain ⟨rfl,rfl⟩ := ha'.inj ha''
    obtain ⟨rfl,rfl⟩ := hb'.inj hb''
    obtain ⟨rfl,rfl,rfl⟩ := ho.unique L hmove hmove'
    exact ⟨hr,hd⟩
  refine ⟨S,?_,hc⟩
  intro a ha y z hy hz hnear
  obtain ⟨b,hb,x,_,ha'⟩ := (hW.product a).mp ha
  obtain ⟨p,hp,c,hc',hb'⟩ := (hZ.product b).mp hb
  obtain ⟨h,r,N,hmove⟩ := ho.read c hc'
  have approx (m : M) (hm : belongs m w) :
      ∃ p' h' x' y' z', belongs p' Y ∧ belongs y' X ∧ belongs z' X ∧ atomLookup R p' y' z' ∧
        groundLabelConstraint w d v h' r N x' y' ∧ atomLookup D p m p' ∧
        samePrefix h h' m ∧ samePrefix x x' m ∧ samePrefix y y' m ∧ samePrefix z z' m := by
    obtain ⟨k,hk,hk'⟩ := ho.modulus m hm
    obtain ⟨n,hn,hmn,hkn⟩ := L.1.bound_step hm hk
    obtain ⟨a',y',z',haW,hy',hz',hS',haa,hyy,hzz⟩ := hnear n hn
    obtain ⟨b',hbZ,x',_,ha''⟩ := (hW.product _).mp haW
    obtain ⟨p',hpY,c',hcX,hb''⟩ := (hZ.product _).mp hbZ
    obtain ⟨h',r',N',hmove'⟩ := ho.read c' hcX
    obtain ⟨hbb,hxx⟩ := (hW.near _ _ _ _ _ _ _ ha haW ha' ha'' hn).mp haa
    obtain ⟨hpp,hcc⟩ := (hZ.near _ _ _ _ _ _ _ hb hbZ hb' hb'' hn).mp hbb
    obtain ⟨hhh,rfl,rfl⟩ := hk' _ _ _ _ _ _ _ _
      (fun i hi => hcc _ ((L.1.member_ordinal hn).1 _ hkn _ hi)) hmove hmove'
    obtain ⟨hr,hcon⟩ := (hc _ _ _ _ _ _ _ _ _ _ haW hpY hy' hz' ha'' hb'' hmove').mp hS'
    exact ⟨p',h',x',y',z',hpY,hy',hz',hr,hcon,hd.2 _ _ _ _ hpp hm hmn,hhh,
      fun i hi => hxx _ (hmn _ hi),fun i hi => hyy _ (hmn _ hi),fun i hi => hzz _ (hmn _ hi)⟩
  apply (hc _ _ _ _ _ _ _ _ _ _ ha hp hy hz ha' hb' hmove).mpr
  constructor
  · apply hR _ hp _ _ hy hz
    intro m hm
    obtain ⟨p',_,_,y',z',hp',hy',hz',hr,_,hd',_,_,hs⟩ := approx m hm
    exact ⟨p',y',z',hp',hy',hz',hr,hd',hs⟩
  · apply groundLabelConstraint.closed L
    intro m hm
    obtain ⟨_,h',x',y',_,_,_,_,_,hc,_,hh,hx,hy,_⟩ := approx m hm
    exact ⟨h',x',y',hc,hh,hx,hy⟩

theorem groundLabelPass.step (L : groundLabelSpace w A d X)
    (ho : groundLabelOpening w X A u P G) (hpop : groundLabelPop w A v t u)
    (hZ : groundLabelProduct w Y D X Z H) (hW : groundLabelProduct w Z H X W F)
    (hc : groundLabelContinues w d X v R P G Y W S) (hp : belongs p Y) :
    groundLabelPass w A d X v R p ↔ ∃ c b, belongs c X ∧ pairCode b p c ∧
      ∀ f, belongs f X → ∃ x a, belongs x X ∧ pairCode a b x ∧ groundLabelEscapes x f w ∧
        groundLabelPass w A d X t S a := by
  constructor
  · rintro ⟨Q,hq,hproj⟩
    obtain ⟨h,hh,r,hr,hur,N,hN,hall⟩ := (groundLabelTest.step L.1 hpop
      (show isSubset Q X from fun _ h => (hproj _ h).1)).mp hq
    obtain ⟨c,hc',hm⟩ := ho.write h r N hh hr hur hN
    obtain ⟨b,hb⟩ := pairCode_exists p c
    have hbZ := (hZ.product _).mpr ⟨p,hp,c,hc',hb⟩
    refine ⟨c,b,hc',hb,?_⟩
    intro f hf
    obtain ⟨x,V,⟨hx,hesc,hsub,hcon⟩,hv⟩ := hall f hf
    obtain ⟨a,ha⟩ := pairCode_exists b x
    have haW := (hW.product _).mpr ⟨b,hbZ,x,hx,ha⟩
    refine ⟨x,a,hx,ha,hesc,V,hv,?_⟩
    intro y hy
    obtain ⟨hy',z,hz,hr⟩ := hproj y (hsub _ hy)
    exact ⟨hy',z,hz,(hc _ _ _ _ _ _ _ _ _ _ haW hp hy' hz ha hb hm).mpr
      ⟨hr,hcon y hy⟩⟩
  · rintro ⟨c,b,hc',hb,hall⟩
    have hbZ := (hZ.product _).mpr ⟨p,hp,c,hc',hb⟩
    obtain ⟨h,r,N,hm⟩ := ho.read c hc'
    obtain ⟨hh,hr,hur,hN⟩ := ho.info _ _ _ _ hm
    obtain ⟨Q,hQ⟩ := ground_separate X
      (exQ (belongsF 4 0 ⊓ atomLookupF 1 2 3 4)) ![X,R,p]
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
      realize_atomLookup] at hQ
    change ∀ y, belongs y Q ↔ belongs y X ∧ ∃ z, belongs z X ∧ atomLookup R p y z at hQ
    refine ⟨Q,(groundLabelTest.step L.1 hpop
      (show isSubset Q X from fun _ h => ((hQ _).mp h).1)).mpr ?_,fun _ => (hQ _).mp⟩
    refine ⟨h,hh,r,hr,hur,N,hN,?_⟩
    intro f hf
    obtain ⟨x,a,hx,ha,hesc,V,hv,hproj⟩ := hall f hf
    have haW := (hW.product _).mpr ⟨b,hbZ,x,hx,ha⟩
    have aux (y : M) (hy : belongs y V) :
        belongs y Q ∧ groundLabelConstraint w d v h r N x y := by
      obtain ⟨hy',z,hz,hs⟩ := hproj y hy
      obtain ⟨hr',hcon⟩ := (hc _ _ _ _ _ _ _ _ _ _ haW hp hy' hz ha hb hm).mp hs
      exact ⟨(hQ _).mpr ⟨hy',z,hz,hr'⟩,hcon⟩
    exact ⟨x,V,⟨hx,hesc,fun _ h => (aux _ h).1,fun _ h => (aux _ h).2⟩,hv⟩

end Michael.Internal
