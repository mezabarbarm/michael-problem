module

public import Michael.First.GroundLabelSelective

/-!
# Narrowing while preserving a test of arbitrary internal length

The inductive hypothesis narrows each section after one response.
The analytic projection theorem selects a narrow collection of packets
which still supplies a response to each challenge. Their union has the
original prescribed width.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w X A d B E C R p v t u : M}

theorem groundLabelSelective.empty (L : groundLabelSpace w A d X)
    (hC : groundLabelColors w X B E C) (hv : isEmptySet v) :
    groundLabelSelective w A d X R p C v := by
  intro Q _ htotal htest g hg
  obtain ⟨x,hx⟩ := (groundLabelTest.empty hv).mp htest
  obtain ⟨z,hz,hr⟩ := htotal _ hx
  obtain ⟨y,hy,_⟩ := hC.graph.entry hz
  obtain ⟨Y,hY,he⟩ := ground_uniformize w (sameF 2 0) ![y] (by
    intro _ _
    simp only [realize_same]
    exact ⟨y,rfl⟩)
  simp only [realize_same] at he
  change ∀ i a, graphAt Y i a → a = y at he
  obtain ⟨I,hI,hpal⟩ := ground_palette L.1 hg hY (B := B) (by
    intro i a ha
    obtain rfl := he i a ha
    exact (hC.word _ _ hy).1)
  obtain ⟨e,heW,he0⟩ := L.1.1.1
  obtain ⟨a,ha,_⟩ := hY.entry heW
  have hcov := ground_palette_first L.1 hg heW he0 ha hI hpal
  obtain rfl := he _ _ ha
  obtain ⟨U,hU⟩ := doubleton_exists x x
  have hU' := singleton_iff.mpr hU
  refine ⟨I,hI,U,(groundLabelTest.empty hv).mpr ⟨x,(hU' _).mpr rfl⟩,?_⟩
  intro x' hx'
  obtain rfl := (hU' _).mp hx'
  exact ⟨hx,z,hz,hr,a,hy,hcov⟩

theorem groundLabelSelective.step (L : groundLabelSpace w A d X)
    (hC : groundLabelColors w X B E C) (hR : groundLabelSectionClosed w X R p)
    (hpop : groundLabelPop w A v t u) (ih : groundLabelSelective w A d X R p C t) :
    groundLabelSelective w A d X R p C v := by
  intro Q hQ htotal htest g hg
  obtain ⟨h,hh,r,hr,hur,N,hN,hall⟩ := (groundLabelTest.step L.1 hpop hQ.1).mp htest
  obtain ⟨f,hf,hsq⟩ := hg.sqrt L.1
  obtain ⟨P,K,hK⟩ := hC.alphabet.packets L.1 hf
  obtain ⟨F,hF⟩ := hK.packets.colors L.1 L.labels
  obtain ⟨D,hD⟩ := ground_baire_levels w X
  obtain ⟨Y,H,hY⟩ := ground_label_product hD.levels X
  obtain ⟨S,hS,he⟩ := hC.packet_trial L hD hY hF hR hQ v h r N
  have hlarge (q : M) (hq : belongs q X) :
      ∃ x a b, belongs x X ∧ belongs a X ∧ pairCode b x a ∧
        groundLabelPass w A d X t S b ∧ groundLabelEscapes x q w := by
    obtain ⟨x,V,⟨hx,hesc,hV,hcon⟩,htest'⟩ := hall q hq
    obtain ⟨U,hU,hU'⟩ := hQ.restricted L v h r N x
    have hsub : isSubset V U := fun _ hy => (hU' _).mpr ⟨hV _ hy,hcon _ hy⟩
    have htU : groundLabelTotal X R p U := fun _ hy => htotal _ (((hU' _).mp hy).1)
    obtain ⟨J,hJ,W,hW,hw⟩ := ih U hU htU (htest'.mono hsub) f hf
    obtain ⟨I,hI,hclip⟩ := hK.clip hJ
    obtain ⟨a,ha,ha'⟩ := hF.onto I hI
    obtain ⟨b,hb⟩ := pairCode_exists x a
    have hbY := (hY.product _).mpr ⟨x,hx,a,ha,hb⟩
    refine ⟨x,a,b,hx,ha,hb,⟨W,hW,?_⟩,hesc⟩
    intro y hy
    obtain ⟨hy',z,hz,hrz,y',hy'',hcov⟩ := hw y hy
    have hyX := hU.1 y hy'
    exact ⟨hyX,z,hz,(he _ _ _).mpr ⟨hbY,hyX,hz,x,a,I,hb,ha',(hU' _).mp hy',
      hz,hrz,y',hy'',hclip y' (hC.word _ _ hy'') hcov⟩⟩
  obtain ⟨I,hI,hthin⟩ := (L.analytic (hpop.prior L.1)).colored L hD hY hS hF hf hlarge
  obtain ⟨J,hJ,hflat⟩ := hK.flatten hsq hI
  obtain ⟨U,hU⟩ := ground_separate Q
    (exQ (groundLabelFitF 0 1 2 3 4 5 6)) ![X,R,p,C,J]
  simp only [exQ,BoundedFormula.realize_ex,realize_groundLabelFit] at hU
  change ∀ y, belongs y U ↔ belongs y Q ∧ ∃ z, groundLabelFit X R p C J y z at hU
  have hux : isSubset U X := fun _ h => hQ.1 _ (((hU _).mp h).1)
  refine ⟨J,hJ,U,(groundLabelTest.step L.1 hpop hux).mpr ?_,fun _ => (hU _).mp⟩
  refine ⟨h,hh,r,hr,hur,N,hN,?_⟩
  intro q hq
  obtain ⟨x,a,b,I',hx,_,hb,⟨W,hW,hw⟩,ha',hcov,hesc⟩ := hthin q hq
  have aux (y : M) (hy : belongs y W) :
      belongs y U ∧ groundLabelConstraint w d v h r N x y := by
    obtain ⟨_,z,_,hs⟩ := hw y hy
    obtain ⟨_,_,_,_,_,_,hb',ha'',hres,hfit⟩ := (he _ _ _).mp hs
    obtain ⟨rfl,rfl⟩ := hb.inj hb'
    obtain rfl := hF.graph.single ha' ha''
    obtain ⟨hz,hrz,y',hy',hc⟩ := hfit
    exact ⟨(hU _).mpr ⟨hres.1,z,hz,hrz,y',hy',
      hflat _ _ (hF.word _ _ ha') hcov hc⟩,hres.2⟩
  exact ⟨x,W,⟨hx,hesc,fun _ h => (aux _ h).1,fun _ h => (aux _ h).2⟩,hW⟩

theorem groundLabelSpace.selective (L : groundLabelSpace w A d X)
    (hC : groundLabelColors w X B E C) (hR : groundLabelSectionClosed w X R p)
    (hv : groundFiniteSequence v A w) : groundLabelSelective w A d X R p C v := by
  obtain ⟨k,hk,hv⟩ := hv
  let φ : Code 8 :=
    allQ (impQ (functionGraphF 8 7 1) (groundLabelSelectiveF 0 1 2 3 4 5 6 8))
  have ind := ground_omega_induction L.1 φ ![w,A,d,X,R,p,C]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_functionGraph,realize_groundLabelSelective] at ind
  apply ind _ _ k hk v hv
  · intro e he a ha
    apply groundLabelSelective.empty L hC
    intro q hq
    obtain ⟨i,hi,_⟩ := ha.1 q hq
    exact he i hi
  · intro i hi ih j hij a ha
    obtain ⟨t,u,ht,_,_,hpop⟩ := groundLabelPop.decompose L.1 hi hij ha
    exact groundLabelSelective.step L hC hR hpop (ih t ht)

end Michael.Internal
