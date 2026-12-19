module

public import Michael.First.GroundLabelNarrow

/-!
# Fusion from terminal families with narrow readings

Select the terminal family and its slalom together, then select all
children for these fixed choices. This constructs both graphs used in
the finite path argument by uniformization in the ground model.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w A d X D R H E S J L F C P Q V G v j k s t x y f b i z U e g h B W r a c I : M}

theorem groundLabelNarrow.choose (ho : groundLabelOrder w A d X D R)
    (hn : groundLabelNarrow w A d X D R) (ht : groundDecisionTable R P w B W)
    (hf : groundFiniteRows R P w B W) (hg : groundWidth w g)
    (hs : groundLabelStates w A D H S) (hH : ∀ Q, belongs Q H → graphAt R Q P) :
    ∃ U, functionOn U S ∧ ∀ x b, graphAt U x b → groundLabelReadPair w A d X R B W g x b := by
  obtain ⟨U,hu,he⟩ := ground_uniformize S
    (groundLabelReadPairF 0 1 2 3 4 5 6 7 8 9) ![w,A,d,X,R,B,W,g] (by
      intro x hx
      obtain ⟨Q,v,i,htag,hq,hh,hv,_⟩ := (hs x).mp hx
      have hp := hH _ hh
      obtain ⟨C,I,hc⟩ := hn Q hq B W (ht.strengthen ho.order.preorder hp)
        (hf.strengthen ho.order.preorder hp) g v hg hv
      obtain ⟨b,hb⟩ := pairCode_exists C I
      simp only [realize_groundLabelReadPair]
      exact ⟨b,Q,v,i,C,I,htag,hb,hc⟩)
  simp only [realize_groundLabelReadPair] at he
  exact ⟨U,hu,he⟩

theorem groundLabelReadPair.row (ho : groundLabelOrder w A d X D R)
    (ht : groundDecisionTable R P w B W) (hh : groundWidth w h)
    (hs : groundLabelStates w A D H S) (hH : ∀ Q, belongs Q H ↔ graphAt R Q P)
    (hj : groundLabelSchedule w A J) (hu : functionOn U S)
    (he : ∀ x b, graphAt U x b → groundLabelReadPair w A d X R B W g x b)
    (hx : belongs x S) : ∃ b, groundLabelReadRow w S J D H R B W h U x b := by
  obtain ⟨b,hb,_⟩ := hu.entry hx
  obtain ⟨Q,v,i,C,I,htag,hci,hc⟩ := he x b hb
  obtain ⟨hq,hq',hv,hi⟩ := hs.info hx htag
  have hqp := (hH Q).mp hq'
  obtain ⟨k,hk,hik⟩ := ho.1.1.1.2 i hi
  obtain ⟨f,hf,he'⟩ := ground_uniformize w
    (groundLabelReadNextF 0 1 2 3 4 5 6 7 8 9 10 11 12) ![J,D,H,R,B,W,h,Q,C,I,k] (by
      intro j hjw
      obtain ⟨s,t,hj',hs',_⟩ := hj.2.1 j hjw
      obtain ⟨T,hT,happ,hbar⟩ := hc.child ho (ht.strengthen ho.order.preorder hqp) hq hv
        hh hk hs' hjw
      obtain ⟨y,hy⟩ := ground_label_tag T t k
      obtain ⟨hTd,_,hTQ⟩ := (ho.2.2.at_iff _ _).mp hT
      have hTH := (hH T).mpr (ho.order.preorder.2.2 _ _ _ hT hqp)
      simp only [realize_groundLabelReadNext]
      refine ⟨y,⟨s,t,T,hj',hy,hTd,hTH,hTd,hTQ,happ⟩,?_⟩
      intro V u hy'
      obtain ⟨rfl,_,_⟩ := hy.inj hy'
      exact hbar)
  simp only [realize_groundLabelReadNext] at he'
  obtain ⟨b',hb'⟩ := pairCode_exists C f
  refine ⟨b',Q,v,i,C,I,k,f,htag,⟨b,hci,hb⟩,hik,hb',hf.bounded_by ?_,he'⟩
  intro j y hy
  obtain ⟨s,t,T,hst,ht',hT⟩ := (he' j y hy).1
  obtain ⟨_,_,hj',_,hv'⟩ := hj.2.1 j (hf.domain hy)
  obtain ⟨rfl,rfl⟩ := hj.1.atom_single hst hj'
  exact (hs y).mpr ⟨T,t,k,ht',hT.1,hT.2.1,hv',hk⟩

theorem groundLabelNarrow.run (ho : groundLabelOrder w A d X D R)
    (hn : groundLabelNarrow w A d X D R) (hp : belongs P D)
    (ht : groundDecisionTable R P w B W) (hf : groundFiniteRows R P w B W)
    (hg : groundWidth w g) (hh : groundWidth w h) :
    ∃ H E S J L F U, belongs P H ∧ groundLabelRun w A d X D H E S J L F ∧
      groundLabelBudget R w B W g h S F U := by
  obtain ⟨H,hH'⟩ := ground_separate D (graphAtF 0 2 1) ![R,P]
  have hH (Q : M) : belongs Q H ↔ graphAt R Q P := by
    simp only [hH',realize_graphAt]
    exact ⟨fun h => h.2,fun h => ⟨(ho.order.preorder.2.1 _ _ h).1,h⟩⟩
  obtain ⟨S,hs⟩ := ground_label_states ho.1.1 A D H
  obtain ⟨J,hj⟩ := ground_label_schedule ho.1
  obtain ⟨E,L,hl,hl'⟩ := ground_function w (sameF 2 0) ![D] (by
    intro i _
    simp only [realize_same]
    exact ⟨D,rfl,fun _ h => h⟩)
  simp only [realize_same] at hl'
  obtain ⟨U,hu,he⟩ := hn.choose ho ht hf hg hs (fun Q => (hH Q).mp)
  obtain ⟨F,hF,hrow⟩ := ground_uniformize S
    (groundLabelReadRowF 0 1 2 3 4 5 6 7 8 9 10 11) ![w,S,J,D,H,R,B,W,h,U] (by
      intro x hx
      simp only [realize_groundLabelReadRow]
      exact groundLabelReadPair.row ho ht hh hs hH hj hu he hx)
  simp only [realize_groundLabelReadRow] at hrow
  refine ⟨H,E,S,J,L,F,U,(hH _).mpr (ho.order.1 _ hp),
    ⟨ho.1,ho.2.1,hs,hj,hl,hF,?_⟩,hu,?_,?_⟩
  · intro x b hb
    obtain ⟨Q,v,i,C,I,k,f,htag,⟨u,hci,hu'⟩,hik,hcf,hf',hy⟩ := hrow x b hb
    obtain ⟨_,_,_,_,_,htag',hci',hc⟩ := he x u hu'
    obtain ⟨rfl,rfl,rfl⟩ := htag.inj htag'
    obtain ⟨rfl,rfl⟩ := hci.inj hci'
    have hi := (hs.info (hF.domain hb) htag).2.2.2
    exact ⟨Q,v,i,htag,D,k,(hl' i hi D).mpr rfl,hik,C,f,hcf,hc.1,hf',
      fun _ _ h => (hy _ _ h).1⟩
  · intro x hx
    obtain ⟨u,hu',_⟩ := hu.entry hx
    obtain ⟨_,_,_,C,I,_,hci,hc⟩ := he _ _ hu'
    exact ⟨C,I,⟨u,hci,hu'⟩,hc.2.1⟩
  · rintro x j y Q v k C I ⟨C',f,⟨b,hb,hfb⟩,hy⟩ htag hci
    obtain ⟨_,_,_,_,_,l,_,_,hci',_,hb',_,hy'⟩ := hrow x b hfb
    obtain ⟨rfl,rfl⟩ := hb.inj hb'
    obtain ⟨rfl,rfl⟩ := hu.atom_single hci hci'
    obtain ⟨⟨_,_,_,_,htag',_⟩,hbar⟩ := hy' j y hy
    obtain ⟨_,_,rfl⟩ := htag.inj htag'
    exact hbar Q v htag

/-- The only remaining local input is narrowing the terminal families. -/
theorem groundLabelNarrow.laver (ho : groundLabelOrder w A d X D R)
    (hn : groundLabelNarrow w A d X D R) : groundLaver D R w := by
  intro P hp B W ht hf f hw
  obtain ⟨g,hg,hsq⟩ := hw.sqrt ho.1.1
  obtain ⟨h,hh,hpath⟩ := hg.paths ho.1.1
  obtain ⟨_,_,_,_,_,_,_,hph,run,lim⟩ := hn.run ho hp ht hf hg hh
  obtain ⟨x,e,hx,he,htag⟩ := run.root hp hph
  obtain ⟨Q,hq⟩ := run.cone hx
  exact ⟨Q,(ho.2.2.at_iff Q P).mpr
    ⟨(ho.2.1 _).mpr (run.condition hx hq),hp,run.cone_below hx htag hq⟩,
    lim.thin run ho.2.2 ht hg hh hsq hpath hx htag he hq⟩

end Michael.Internal
