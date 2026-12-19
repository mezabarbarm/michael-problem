module

public import Michael.Forcing.GroundLotteryLaver
public import Michael.Forcing.GroundProjectedMasters
public import Michael.Forcing.GroundSuccessorPreservation
public import Michael.First.GroundLabelLaver
public import Michael.Ultra.GroundTreeLaver
public import Michael.Model.GroundSumContinuum

/-! # Laver property at each interpreted stage of the internal sum iteration -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [hzfc : M ⊨ ZFC.theory]
variable {P R t T C w W K κ I β Q S b F H Z m U : M}

theorem groundSum.laver (h : groundSum w Q Z m) (hw : omegaSet w) (hk : groundHartogs w K)
    (hW : powerSet W w) (hWK : embeds W K) : groundLaver Q Z w := by
  obtain ⟨D,P,⟨_,_,_,R,hd⟩,⟨_,_,_,S,t,he,hp⟩,I,F,hi,hf,hl⟩ := h
  have hcol := (he ⟨K,W,hk,hW,hWK⟩).2
  refine hl.laver ?_ ?_
  · intro i B hb
    rcases (hf.2 i (hf.1.domain hb) B).mp hb with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨S,hp.2.2.2.2.2.2.1,hp.laver hw hcol⟩
    · exact ⟨R,hd.2.2,hd.laver⟩
  · obtain ⟨i,_,ho⟩ := hw.1.1
    have hI := (hi i).mpr (.inl ho)
    exact ⟨i,P,t,(hf.2 i hI P).mpr (.inl ⟨ho,rfl⟩),(hp.laws hw).1.2.2.2.1⟩

theorem groundSumChoice.laver (h : groundSumChoice K Q Z m) (hw : omegaSet w)
    (hk : groundHartogs w K) (ho : forcingOrder Q Z m) : groundLaver Q Z w := by
  obtain ⟨u,W,hu,hW,h⟩ := h
  obtain rfl : u = w := extensionality fun a => ⟨hu.2 w hw.1 a,hw.2 u hu.1 a⟩
  rcases h with ⟨hWK,h⟩|⟨_,h⟩
  · exact h.laver hu hk hW hWK
  intro p hp B V hd _ f hf
  refine ⟨p,ho.1 p hp,?_⟩
  intro i hi a ha D hD
  obtain ⟨r,y,hr,hy⟩ := (hd i hi).2 p (ho.1 p hp)
  have hs : singletonSet D y := by
    intro z
    constructor
    · intro hz
      obtain ⟨s,hs⟩ := (hD z).mp hz
      have hs' := (ho.2.1 _ _ hs.1).1
      have hr' := (ho.2.1 _ _ hr).1
      obtain rfl : s = r := ((h s).mp hs').trans ((h r).mp hr').symm
      exact (hd i hi).1 _ _ _ _ hs hy ⟨s,ho.1 s hs',ho.1 s hs'⟩
    · rintro rfl
      exact (hD _).mpr ⟨r,hy⟩
  exact hs.embed_nonempty (hf.2.1 i a ha)

private theorem first_countable [Countable M] {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hk : groundHartogs w K)
    (hcap : groundCountableCapture P R w K) :
    groundHartogs (hg.embed ho w) (hg.embed ho K) := by
  apply hg.embed_hartogs ho hw.ordinal hk
  refine ⟨(hg.embed_ordinal ho K).mpr hk.cardinal.1,?_⟩
  intro a ha f hf
  obtain ⟨A,hA,rfl⟩ := (hg.belongs_embed_iff ho a K).mp ha
  obtain ⟨u,rfl⟩ := hg.interpret_surjective ho.preorder f
  obtain ⟨p,hp,h⟩ := (hg.surjection_iff ho u A K).mp hf
  obtain ⟨W,hW,hu⟩ := h.table (hk.cardinal.1.1 A hA)
  obtain ⟨q,D,hq,hd,he⟩ := hcap p (hg.domain hp) A hA W hW
  apply hk.large
  apply hd.of_subset
  intro y hy
  obtain ⟨x,r,hx,hr,_,hy',e⟩ := hu y hy q hq
  exact he x hx r y ⟨hr,hy',e⟩

def groundFirstCaptureCriterionF : language.Sentence :=
  allQ (allQ (allQ (allQ (allQ (impQ
    (forcingOrderF 0 1 2 ⊓ (omegaSetF 3 ⊓ (groundHartogsF 3 4 ⊓ groundCountableCaptureF 0 1 3 4)))
    (exQ (checkedNameF 0 2 4 5 ⊓
      groundForcesF (cardinalSetF (0 : Fin 1)) 0 1 2 (fun _ => 5))))))))

theorem realize_groundFirstCaptureCriterion (M : Type u) [language.Structure M] :
    (M ⊨ groundFirstCaptureCriterionF) ↔
      ∀ P R t w K : M, forcingOrder P R t → omegaSet w → groundHartogs w K →
        groundCountableCapture P R w K → ∃ k, checkedName P t K k ∧
          groundForces P R (cardinalSetF (0 : Fin 1)) t (fun _ => k) := by
  change BoundedFormula.Realize groundFirstCaptureCriterionF
    (default : Empty → M) (default : Fin 0 → M) ↔ _
  simp only [groundFirstCaptureCriterionF,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_forcingOrder,realize_omegaSet,realize_groundHartogs,realize_groundCountableCapture,
    realize_checkedName,realize_groundForces,Function.comp_def,and_imp]
  rfl

theorem GroundGeneric.first_of_capture {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hk : groundHartogs w K)
    (hcap : groundCountableCapture P R w K) :
    groundHartogs (hg.embed ho w) (hg.embed ho K) := by
  have h : M ⊨ groundFirstCaptureCriterionF := by
    apply valid_of_countable_models ZFC.theory _ _ hzfc
    intro N _ _ hN
    let : N ⊨ ZFC.theory := hN
    apply (realize_groundFirstCaptureCriterion N).mpr
    intro Q S u v I hq hv hi hct
    refine ⟨_,hq.checked I,?_⟩
    apply (groundForces_iff_generics hq.preorder hq.2.2.2.1
      (cardinalSetF (0 : Fin 1)) (fun _ => hq.check I)).mpr
    intro G hg _
    exact (realize_cardinalSet _ _ _).mpr (first_countable hg hq hv hi hct).cardinal
  obtain ⟨k,hk',hf⟩ := (realize_groundFirstCaptureCriterion M).mp h P R t w K ho hw hk hcap
  rw [hk'.unique (ho.checked K)] at hf
  have h' := (hg.truth ho.preorder (cardinalSetF (0 : Fin 1)) (fun _ => ho.check K)).mpr
    ⟨t,hg.top_mem ho,hf⟩
  exact hg.embed_hartogs ho hw.ordinal hk ((realize_cardinalSet _ _ _).mp h')

theorem groundPrefixStage.first (hf : groundPrefixStage P R T C w β Q S b F)
    (ho : preorderOn P R) (hm : groundMasterSupply P R w) (hw : omegaSet w)
    (hk : groundHartogs w K) {G : Set M} (hg : GroundGeneric Q S G) :
    groundHartogs (hg.embed hf.order w) (hg.embed hf.order K) :=
  hg.first_of_capture hf.order hw hk ((hf.proj.masters ho hf.onto hm).countable_capture
    hf.order.preorder hw hk)

theorem groundSumIteration.laver_step (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply P R w)
    (hf : groundPrefixStage P R T C w β Q S b F)
    {G : Set M} (hg : GroundGeneric Q S G) (hz : groundRegularOrder Q S H Z m)
    (hstep : groundIterandSpec groundSumStepF ![K] β U Q S b H Z m) :
    groundLaver (hg.interpret hf.order.preorder ⟨H,hz.1⟩)
      (hg.interpret hf.order.preorder ⟨Z,hz.2.1⟩) (hg.embed hf.order w) := by
  let _ := hg.zfc hf.order
  have hk := hf.first h.2.2.2.2.2.preorder hm hs.omega hs.first hg
  obtain ⟨ho,_,_,hc⟩ := hg.sum_step hf.order hz hstep
  exact hc.laver (hg.embed_omega hf.order hs.omega) hk ho

end Michael.Internal
