module

public import Michael.Forcing.GroundRelativeLaverPredensityLink

/-!
# Limit capture from local choices

The two input formats are (a) a step verified on the cone of the new
prefix, retaining the tag of the old choice; (b) a thinned request
whose members, but not necessarily the request, lie in U. Neither format
needs a closed thread. For the Laver conclusion alone the final master
test and the requirement of support inside U can both be omitted.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K U γ S L I F A i j p q V V' P R Q Z π σ τ W B D Y H f : M}

/-- Literal progress of the previous choice on the cone implies the link
needed for persistence at every later cut. -/
theorem groundLaverLocalStage.limit_link
    (hS : groundLayer T C w γ S L) (hQ : groundLayer T C w j Q Z)
    (hτ : groundHistoryProjection τ Q P i) (hQp : belongs q Q)
    (hA : functionOn A I) (hv : graphAt A i V) (hv' : graphAt A j V')
    (hstep : ∀ d y a, graphAt Z d q → graphAt V' d y → graphAt τ d a →
      ∃ x, graphAt V a x ∧ graphAt L y x) :
    groundLaverLimitLink T S L A i j q := by
  rintro s y hs hsp ⟨Z',d,hZ',hd,hy⟩
  obtain rfl := hA.single hZ' hv'
  have hdQ := (hQ.1 d).mpr (hd.history ((hS.1 s).mp hs))
  have hdq := (hQ.2.at_iff _ _).mpr ⟨hdQ,hQp,hsp.restrict (fun _ e => e) hd
    ⟨((hQ.1 q).mp hQp).1.1,fun _ e => e⟩⟩
  obtain ⟨a,_,hda,_⟩ := hτ.1.2 d hdQ
  obtain ⟨x,hx,hyx⟩ := hstep d y a hdq hy hda
  exact ⟨x,⟨V,a,hv,(hτ.2 _ _ hda).trans hd,hx⟩,hyx⟩

/-- Apply an off-hull predense request directly to the next local stage.
Only the membership of its selected values in U survives in the stage. -/
theorem groundLocalAdvance.local_stage
    (h : groundLocalAdvance P R Q Z τ U)
    (hr : preorderOn P R) (hz : preorderOn Q Z)
    (hS : groundLayer T C w γ S L) (hP : groundLayer T C w i P R)
    (hQ : groundLayer T C w j Q Z) (hij : isSubset i j)
    (hπ : groundHistoryProjection π S P i) (hσ : groundHistoryProjection σ S Q j)
    (hτ : groundHistoryProjection τ Q P i)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (ht : groundThread P R π W V) (hn : groundNextRequest R L π V D Y)
    (hd : isSubset D S) (hby : isSubset B Y) (hbu : isSubset B U)
    (hu : ∀ x y, belongs x U → graphAt σ x y → belongs y U)
    (hpre : groundProjectedPredense R π B p) :
    ∃ q V', groundLaverLocalStage T C w U S L j q V' ∧ groundRestriction p q i ∧
      (∀ a x, graphAt V' a x → belongs x D ∧ belongs x B) ∧
      ∀ I A, functionOn A I → graphAt A i V → graphAt A j V' →
        groundLaverLimitLink T S L A i j q := by
  obtain ⟨q,V',hq,hpq,hm',hpred,ht',hval,hlink⟩ :=
    h.limit_link hr hz hS hP hQ hij hπ hσ hτ hp hm ht hn hd hby hbu hu hpre
  have hbs : isSubset B S := fun x hx => hd x ((hn x).mp (hby x hx)).1
  exact ⟨q,V',⟨Q,Z,σ,B,hQ,hσ,hq,hm',hbs,hpred,ht',
    fun a x _ hx => (hval a x hx).1⟩,hpq,fun a x hx => (hval a x hx).2,hlink⟩

namespace groundLaverLocalChain
variable (h : groundLaverLocalChain T C w U γ S L I F A)
  (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ)
  (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L)
include h hm hγ hγκ hS

/-- Capturing rows does not require scheduling all old dense sets. -/
theorem slalom (hp : belongs p S)
    (hstart : groundLaverLimitScheduled T S U I F A (fun x => graphAt L x p))
    (hsl : groundSlalom w f H)
    (hrows : ∀ n, belongs n w → groundLaverLimitScheduled T S U I F A (fun x =>
      ∀ r y, groundDecision L p B W n r y → groundCompatible L r x →
        ∀ D, graphAt H n D → belongs y D)) :
    ∃ q, graphAt L q p ∧
      (∀ i r, graphAt F i r → groundRestriction r q i) ∧ groundThinRows L q w B W f := by
  obtain ⟨q,⟨hq,hr⟩,_⟩ := h.concatenate hm.omega hγ hS
  have ho := hm.order hγ hγκ hS
  have hqp : graphAt L q p := by
    by_contra hnot
    obtain ⟨s,_,hsq,hbad⟩ := hm.separative _ hγ hγκ _ _ hS q p hq hp hnot
    obtain ⟨x,_,hxp,z,hzs,hzx⟩ := h.meet hm hγ hγκ hS hr hstart hsq
    exact hbad z (ho.2.1 _ _ hzs).1 hzs (ho.2.2 _ _ _ hzx hxp)
  refine ⟨q,hqp,hr,groundThinRows.of_cover hsl ?_⟩
  intro n hn r y hdec D hD
  obtain ⟨x,_,hrow,hcomp⟩ := h.meet hm hγ hγκ hS hr (hrows n hn) hdec.1
  exact hrow r y ⟨ho.2.2 _ _ _ hdec.1 hqp,hdec.2⟩ hcomp D hD

/-- The decision of the first row also schedules the initial condition. -/
theorem rows (hp : belongs p S)
    (ht : groundDecisionTable L p w B W) (hsl : groundSlalom w f H)
    (hrows : ∀ n, belongs n w → groundLaverLimitScheduled T S U I F A (fun x =>
      ∃ z, groundDecision L p B W n x z ∧ ∀ D, graphAt H n D → belongs z D)) :
    ∃ q, graphAt L q p ∧ groundThinRows L q w B W f := by
  obtain ⟨e,he,_⟩ := hm.omega.1.1
  obtain ⟨i,u,hi,hu,hr⟩ := hrows e he
  have hstart : groundLaverLimitScheduled T S U I F A (fun x => graphAt L x p) := by
    refine ⟨i,u,hi,hu,?_⟩
    intro s x hs hsu hread hx
    obtain ⟨z,hz,_⟩ := hr s x hs hsu hread hx
    exact hz.1
  obtain ⟨q,hq,_,hthin⟩ := h.slalom hm hγ hγκ hS hp hstart hsl
    (fun n hn => groundLaverLimitChain.schedule_decision (ht n hn) (hrows n hn))
  exact ⟨q,hq,hthin⟩

end groundLaverLocalChain

/-- Interface with the definition of Laver in the ground model. All rows
of one table must use the same chain and slalom; distinct tables need
not share them. -/
theorem groundLayer.laver_of_local_chains (hS : groundLayer T C w γ S L)
    (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hc : ∀ p, belongs p S → ∀ B W, groundDecisionTable L p w B W →
      groundFiniteRows L p w B W → ∀ f, groundWidth w f →
        ∃ U I F A H, groundMasterSystem T C w κ K U ∧
          groundLaverLocalChain T C w U γ S L I F A ∧ groundSlalom w f H ∧
          ∀ n, belongs n w → groundLaverLimitScheduled T S U I F A (fun x =>
            ∃ z, groundDecision L p B W n x z ∧ ∀ D, graphAt H n D → belongs z D)) :
    groundLaver S L w := by
  intro p hp B W ht hf f hw
  obtain ⟨U,I,F,A,H,hm,h,hsl,hrows⟩ := hc p hp B W ht hf f hw
  exact h.rows hm hγ hγκ hS hp ht hsl hrows

end Michael.Internal
