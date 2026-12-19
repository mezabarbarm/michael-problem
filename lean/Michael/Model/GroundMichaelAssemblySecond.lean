module

public import Michael.Model.GroundMichaelAssemblyUltra
public import Michael.Model.GroundMichaelRemaining
public import Michael.Model.GroundSumLaver

/-! # Empty tags supply the second compact scheme

It suffices to obtain the slow estimates on the rows in the
ultrafilter extension alone. The copying of the quotient, transfer of
Laver, compactness and stationarity are not hypotheses here. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
  {w W K κ I C T H Z t : M} {G : Set M}

def groundUltraReadyScheme (N : Type u) [language.Structure N] [N ⊨ ZFC.theory] : Prop :=
  ∀ w Ω L U P R t : N, ∀ G : Set N, ∀ ho : forcingOrder P R t, ∀ hg : GroundGeneric P R G,
    omegaSet w → groundUltraPresentation w Ω L U P R t →
    groundUltraSelectors Ω w U → groundUltraColors Ω w U → hg.ultraReady ho w

theorem groundSumIteration.second_compact_cuts
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C)
    (hi : ∀ (N : Type u) [language.Structure N] [N ⊨ ZFC.theory] [Countable N],
      groundUltraReadyScheme N) :
    groundSecondCompactScheme T C w κ H Z t h.2.2.2.2.2 := by
  intro G hg hl B hB f hf'
  let ho := h.2.2.2.2.2
  have hp := h.proper hs
  obtain ⟨j,_,hj⟩ := hs.omega.1.1
  obtain ⟨δ,hδ,hc,hcl,_,s,hsG,hr⟩ := h.hits_tag_above hs hp hg (.inl hj)
    (hs.second.above hs.first.cardinal.1) f hf'
  obtain ⟨P,R,b,F,hf,q,z,m,N,hSum,hN,⟨y,hy,x,hyx⟩,hImage⟩ :=
    hr.read h hs hp hg ho hδ hsG
  let hq := hg.project ho.preorder hf.proj
  let _ := hq.zfc hf.order
  let _ : Countable (hq.Extension hf.order.preorder) :=
    (hq.interpret_surjective hf.order.preorder).countable
  obtain ⟨e,A,L,l,E,_,heκ,hk,tr,back⟩ :=
    GroundTagImage.adjacent h hs hg ho hδ hf hN hSum.order hImage
  obtain ⟨D',D,_,⟨Ω,L₀,U₀,J,d,hEnh,hD⟩,I',U,hI,hU,hlot⟩ := hSum
  let i := hq.embed hf.order j
  have hem := hq.embed_empty hf.order hj
  have hi' := (hI i).mpr (.inl hem)
  have hit := (hU.2 i hi' D).mpr (.inl ⟨hem,rfl⟩)
  have hw := hq.embed_omega hf.order hs.omega
  have hd := (hD.laws hw).1
  obtain ⟨V,hJ,_,toJ,fromJ⟩ := hlot.component_traces hN hit hi' hD.2.2.2.2.2.2.1 hd hy hyx
  obtain ⟨D₀,hD₀⟩ := ground_powerset (hq.embed hf.order w)
  have hk₀ := hf.first ho.preorder (hp.masters hs.omega) hs.omega hs.first hq
  obtain ⟨hSel,hCol⟩ := hEnh ⟨_,_,hk₀,hD₀,h.prefix_continuum hs hp hδ hf hq hD₀⟩
  have ready := hi (hq.Extension hf.order.preorder) _ Ω L₀ U₀ D J d V hd hJ hw hD hSel hCol
  let c := hq.tail_check hf.order hs.omega
  exact ⟨δ,hδ,hc,hcl,P,R,b,F,hf,hf.proj.slow_at_ultra hk.proj hk.onto ho hf.order hk.order
    hg hs.omega (hl e heκ A L l E hk) hd hJ ready ((fromJ.pre_check c).trans tr)
      (back.trans (toJ.pre_check c)) hB⟩

end Michael.Internal
