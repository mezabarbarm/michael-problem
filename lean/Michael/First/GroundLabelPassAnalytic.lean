module

public import Michael.First.GroundLabelPass

/-!
# Analyticity of the parameterized ordered test

The induction is internal to the model and ranges over all finite
lists of addresses, with no standardness hypothesis. Each successor
step uses closedness of the continuation and the splitting criterion.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w X A d Y D Z H W F u P G c h r N v t x y R S p : M}

theorem groundLabelPassAnalytic.empty (L : groundLabelSpace w A d X) (hv : isEmptySet v) :
    groundLabelPassAnalytic w A d X v := by
  intro Y D R hd hR
  obtain ⟨G,hG,he⟩ := hR.project L.1 L.labels hd
  refine ⟨G,hG,fun p hp => Iff.trans ?_ (he p hp)⟩
  constructor
  · rintro ⟨V,hv',hh⟩
    obtain ⟨x,hx⟩ := (groundLabelTest.empty hv).mp hv'
    obtain ⟨hx',z,hz,hr⟩ := hh x hx
    exact ⟨x,z,hx',hz,hr⟩
  · rintro ⟨x,z,hx,hz,hr⟩
    obtain ⟨U,hU⟩ := doubleton_exists x x
    have hU' := singleton_iff.mpr hU
    refine ⟨U,(groundLabelTest.empty hv).mpr ⟨x,(hU' _).mpr rfl⟩,?_⟩
    intro y hy
    obtain rfl := (hU' _).mp hy
    exact ⟨hx,z,hz,hr⟩

theorem groundLabelPassAnalytic.step (L : groundLabelSpace w A d X)
    (hpop : groundLabelPop w A v t u) (hu : belongs u A)
    (ih : groundLabelPassAnalytic w A d X t) : groundLabelPassAnalytic w A d X v := by
  intro Y D R hd hR
  obtain ⟨P,G,ho⟩ := ground_label_opening L hu
  obtain ⟨Z,H,hZ⟩ := ground_label_product hd X
  obtain ⟨W,F,hW⟩ := ground_label_product hZ.levels X
  obtain ⟨S,hS,hc⟩ := ho.continuation L hd hR hZ hW v
  obtain ⟨I,hI,hi⟩ := ih W F S hW.levels hS
  obtain ⟨B,hB,hb⟩ := hI.uncurry hW
  obtain ⟨K,hK,hk⟩ := hB.large L.1 L.labels hZ.levels
  obtain ⟨J,hJ,hj⟩ := hK.project L.1 L.labels hd hZ
  refine ⟨J,hJ,fun p hp => ?_⟩
  rw [groundLabelPass.step L ho hpop hZ hW hc hp,← hj _ hp]
  constructor
  · rintro ⟨c,b,hc',hpc,hall⟩
    have hbZ := (hZ.product b).mpr ⟨p,hp,c,hc',hpc⟩
    have hlarge : groundLabelLarge w X B b := by
      intro f hf
      obtain ⟨x,a,hx,hax,hesc,hpass⟩ := hall f hf
      have haW := (hW.product a).mpr ⟨b,hbZ,x,hx,hax⟩
      obtain ⟨z,hz,hz'⟩ := (hi _ haW).mp hpass
      exact ⟨x,z,hx,hz,(hb _ _ _ hbZ hx hz).mpr ⟨a,hax,hz'⟩,hesc⟩
    obtain ⟨r,hr,hr'⟩ := (hk _ hbZ).mp hlarge
    exact ⟨c,r,hc',hr,b,hpc,hr'⟩
  · rintro ⟨c,r,hc',hr,b,hpc,hr'⟩
    have hbZ := (hZ.product b).mpr ⟨p,hp,c,hc',hpc⟩
    have hlarge := (hk _ hbZ).mpr ⟨r,hr,hr'⟩
    refine ⟨c,b,hc',hpc,?_⟩
    intro f hf
    obtain ⟨x,z,hx,hz,hbz,hesc⟩ := hlarge f hf
    obtain ⟨a,hax,hz'⟩ := (hb _ _ _ hbZ hx hz).mp hbz
    have haW := (hW.product a).mpr ⟨b,hbZ,x,hx,hax⟩
    exact ⟨x,a,hx,hax,hesc,(hi _ haW).mpr ⟨z,hz,hz'⟩⟩

theorem groundLabelSpace.analytic (L : groundLabelSpace w A d X)
    (hv : groundFiniteSequence v A w) : groundLabelPassAnalytic w A d X v := by
  obtain ⟨k,hk,hv⟩ := hv
  let φ : Code 5 :=
    allQ (impQ (functionGraphF 5 4 1) (groundLabelPassAnalyticF 0 1 2 3 5))
  have ind := ground_omega_induction L.1 φ ![w,A,d,X]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_functionGraph,realize_groundLabelPassAnalytic] at ind
  apply ind _ _ k hk v hv
  · intro e he a ha
    apply groundLabelPassAnalytic.empty L
    intro p hp
    obtain ⟨i,hi,_⟩ := ha.1 p hp
    exact he i hi
  · intro i hi ih j hij a ha
    obtain ⟨t,u,ht,_,hu,hpop⟩ := groundLabelPop.decompose L.1 hi hij ha
    exact groundLabelPassAnalytic.step L hpop (ha.value ((hij _).mpr (.inr rfl)) hu)
      (ih t ht)

end Michael.Internal
