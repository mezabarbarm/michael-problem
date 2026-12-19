module

public import Michael.Model.GroundMichaelAssemblyAdjacent
public import Michael.Model.GroundMichaelAssemblyProper

/-! # First compact clause at stationary many cuts of the actual iteration

The tag can be fixed in the ground because all nonempty tags use the
same label forcing. The real to be inserted need not exist in the ground:
its trace in the selected prefix is the parameter of the compact map.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
  {w W K κ I C T H Z t : M} {G : Set M}

theorem groundSumIteration.first_compact_cuts
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C)
    (hg : GroundGeneric H Z G) (ho : forcingOrder H Z t)
    (hl : ∀ γ, belongs γ κ → ∀ A L l E,
      ∀ hk : groundPrefixStage H Z T C w γ A L l E,
        (hg.project ho.preorder hk.proj).hasFactorLaver hk.order E H Z w)
    {B : hg.Extension ho.preorder} (hB : baireSpace B (hg.embed ho w)) :
    ∀ a, groundMonPlus (hg.embed ho w) a →
      groundHitsOldCuts w κ fun δ =>
        ∃ P R b F, ∃ hf : groundPrefixStage H Z T C w δ P R b F,
          let hq := hg.project ho.preorder hf.proj
          ∃ d, GroundRealTrace hq hf.order hg ho w d a ∧ hq.insertionAt hf.order hg ho w d B := by
  intro a ha f hf'
  have hp := h.proper hs
  obtain ⟨j,hj⟩ := hs.omega.monPlus
  obtain ⟨δ,hδ,hc,hcl,⟨s,hsG,hr⟩,hreal⟩ := h.hits_tag_with_real hs hp (.inr hj) ha f hf'
  obtain ⟨P,R,b,F,hf,q,z,m,N,hSum,hN,⟨y,hy,x,hyx⟩,hImage⟩ :=
    hr.read h hs hp hg ho hδ hsG
  let hq := hg.project ho.preorder hf.proj
  let _ := hq.zfc hf.order
  obtain ⟨d,hd,hd'⟩ := hreal P R b F hf
  obtain ⟨e,A,L,l,E,_,heκ,hk,tr,back⟩ :=
    GroundTagImage.adjacent h hs hg ho hδ hf hN hSum.order hImage
  obtain ⟨D,D',⟨α,r,X,J,hD⟩,_,I',U,hI,hU,hlot⟩ := hSum
  let i := hq.embed hf.order j
  have hi := hq.embed_monPlus hf.order hj
  have hi' := (hI i).mpr (.inr hi)
  have hit := (hU.2 i hi' D).mpr (.inr ⟨hi.nonempty (hq.embed_omega hf.order hs.omega),rfl⟩)
  obtain ⟨V,hJ,_,toJ,fromJ⟩ := hlot.component_traces hN hit hi' hD.2.2 hD.order hy hyx
  let c := hq.tail_check hf.order hs.omega
  exact ⟨δ,hδ,hc,hcl,P,R,b,F,hf,d,hd,hf.proj.insertion_at_label hk.proj ho hf.order hk.order
    hg hs.omega (hl e heκ A L l E hk) hD hJ hd'.1 ((fromJ.pre_check c).trans tr)
      (back.trans (toJ.pre_check c)) hB⟩

end Michael.Internal
