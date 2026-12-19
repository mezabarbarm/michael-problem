module

public import Michael.Forcing.GroundCSLaverBlank
public import Michael.Model.GroundSumPrefixBanks
public import Michael.Model.GroundSumSystems

/-!
# From shorter intervals to Laver at a limit

The only interval inputs are Laver of the actual shorter quotients
and the tagged master extension property on a club of hulls. In
particular, the latter need only hold on the original history carrier.
The auxiliary names depend on the test and on the three widths, but
not on the hull. No choices are made along an external omega sequence.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w γ S L D V A X K κ J I W₀ H Z t : M}

theorem groundPrefixAdvances.widen
    (h : groundClosedSets w A (groundPrefixAdvances T C w γ))
    (ha : groundHistoryParameters κ C w D V A)
    (hw : omegaSet w) (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hAX : isSubset A X) :
    groundClosedSets w X (groundPrefixAdvances T C w γ) := by
  apply (h.of_subsets hw hAX).imp
  rintro U _ _ ⟨U',hu,hs⟩ i j hij hj hiU hjU P R Q Z τ hP hQ hτ p hp hm F hF
  have hD : isSubset γ D := fun i hi => (ha.cuts i).mpr (.inl (hγκ _ hi))
  have hiD := hD i (hγ.1 j hj i hij)
  have hjD := hD j hj
  have hpA := ha.parameters hiD hP.1 R
  have hqA := ha.parameters hjD hQ.1 Z
  have hm' : groundMasterOn P R U' p := by
    intro Y hY hd r hr
    obtain ⟨a,haU,haY,hc⟩ := hm Y ((hu Y).mp hY).1 hd r hr
    exact ⟨a,(hu a).mpr ⟨haU,hpA.1 a (hd.1 a haY)⟩,haY,hc⟩
  have hF' : groundLocalRequest R Q τ U' p F := by
    refine ⟨?_,hF.2⟩
    intro a x hax
    obtain ⟨hxu,hx,hg⟩ := hF.1 a x hax
    exact ⟨(hu _).mpr ⟨hxu,hqA.1 _ hx⟩,hx,hg⟩
  obtain ⟨s,hsp,hmS,hh⟩ := hs i j hij hj ((hu i).mpr ⟨hiU,ha.cut _ hiD⟩)
    ((hu j).mpr ⟨hjU,ha.cut _ hjD⟩) P R Q Z τ hP hQ hτ p hp hm' F hF'
  exact ⟨s,hsp,hmS.of_intersection hqA hu,hh⟩

variable [Countable M]

set_option maxHeartbeats 1200000

theorem groundSumIteration.laver_at_clock
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hγκ : belongs γ κ) (hwγ : isSubset w γ) (hS : groundLayer T C w γ S L)
    (hj : functionGraph J w γ)
    (hpos : ∀ e j, isEmptySet e → graphAt J e j → belongs e j)
    (hinc : ∀ n m i j, isSuccessor n m → graphAt J n i → graphAt J m j → belongs i j)
    (hco : ∀ k, belongs k γ → ∃ n i, graphAt J n i ∧ belongs k i)
    (ha : groundHistoryParameters κ C w D V A)
    (hadv : groundClosedSets w A (groundPrefixAdvances T C w γ))
    (hbound : groundPrefixIntervals T C w γ)
    (ih : ∀ i, belongs i γ → ∀ P R, groundLayer T C w i P R → groundLaver P R w) :
    groundLaver S L w := by
  have hk := hs.second.cardinal.1
  have hγ := hk.member hγκ
  have hsub := hk.1 γ hγκ
  have hw := hs.omega
  have hc := hs.alphabet
  have hD : isSubset γ D := fun i hi => (ha.cuts i).mpr (.inl (hsub _ hi))
  have hSV := ha.stage ((ha.cuts γ).mpr (.inl hγκ)) hS.1
  obtain ⟨S',L',_,hS',hL',_,ho⟩ := h.1.order hc hsub hγ.1
  obtain ⟨rfl,rfl⟩ := hS.unique ⟨hS',hL'⟩
  have hl := ho.preorder
  intro b hb B W ht hfin f hf
  obtain ⟨E,hE,he⟩ := ht.alphabet hl hb hfin
  obtain ⟨g,hg,hfg⟩ := groundWidth.sqrt hw hf
  obtain ⟨l,hl',hgl⟩ := groundWidth.sqrt hw hg
  obtain ⟨d,hd,hld⟩ := groundWidth.sqrt hw hl'
  obtain ⟨m,hm⟩ := groundWidth.cutoffs hw hd
  obtain ⟨F,hF,hwds⟩ := ht.prefix_family hfin hw hγ hsub hc h.1 hS hl
  obtain ⟨G,hG⟩ := hbound.banks hw hγ hsub hc h.1 hS hl hd hm hF hwds
  obtain ⟨Y,hY⟩ := doubleton_exists G J
  obtain ⟨B₀,hB₀⟩ := ground_union₂ A Y
  obtain ⟨M₀,hBM,hM⟩ := ground_transitive_bound B₀
  have hGM := hM _ hBM G ((hB₀ G).mpr (.inr ((hY _).mpr (.inl rfl))))
  have hJM := hM _ hBM J ((hB₀ J).mpr (.inr ((hY _).mpr (.inr rfl))))
  have hAM : isSubset A M₀ := fun x hx => hM _ hBM x ((hB₀ x).mpr (.inl hx))
  have hprefix : ∀ i, belongs i γ → ∃ P R t, groundLayer T C w i P R ∧
      groundBlank t i ∧ forcingOrder P R t ∧ groundLaver P R w := by
    intro i hi
    obtain ⟨P,R,t,hP,hR,hb,ho⟩ := h.1.order hc (hk.1 i (hsub i hi)) (hγ.member hi).1
    exact ⟨P,R,t,⟨hP,hR⟩,hb,ho,ih i hi P R ⟨hP,hR⟩⟩
  obtain ⟨X,hMX,hX,hr⟩ := groundCSRead.blank_layers hw hE hg hl' hd hgl hld hprefix M₀ M₀
  have hAX : isSubset A X := fun a e => hMX a (hAM a e)
  have hwX : isSubset w X := fun i hi => hAX i (ha.cut i (hD _ (hwγ i hi)))
  have hsys := h.systems hs (ha.cs_widen hAX)
  have htst := groundClosedSets.word_cut_capture hw ha hX hAX hSV T
  have hcpu := groundPrefixAdvances.widen hadv ha hw hγ hsub hAX
  have hm1 := groundClosedSets.constant hw (hMX G hGM)
  have hm2 := groundClosedSets.constant hw (hMX J hJM)
  have hm3 := groundClosedSets.constant hw (hAX b (ha.point b (hSV b hb)))
  have hconst := hm1.and hw (hm2.and hw hm3)
  obtain ⟨O,hO,hall⟩ := hsys.and hw (htst.and hw (hr.and hw
    (hcpu.and hw ((groundClosedSets.cs_eval hw hX).and hw hconst))))
  obtain ⟨U,hwU,hUX,hu,hcl⟩ := hO.close hw hwX (embeds.refl w)
  obtain ⟨sys,hcapt,hread,hpair,hev,hgu,hju,hbu⟩ := hall U hUX hu hcl
  obtain ⟨e,hew,_⟩ := hw.1.1
  have heU := hwU e hew
  exact hG.capture sys hγ hsub hS hl hb ht hE.1 he hj hpos hinc hco hF hwds hwU
    (hbu e heU) (hju e heU) hf hg hfg hd hm hD hcapt hM hGM (hgu e heU) hev hread hpair

end Michael.Internal

