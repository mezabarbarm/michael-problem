module

public import Michael.Forcing.GroundNestedPrefixes
public import Michael.Forcing.GroundCompressedBits
public import Michael.Forcing.GroundCountableSupportCut
public import Michael.Forcing.GroundRealStageSystem

/-! # Continuity of the real sets at internally uncountable cofinality -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w W K κ I C T δ Q Z b F : M} {G : Set M}

theorem GroundGeneric.prefix_real_limit (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hm : groundMasterSupply P R w) (hδ : belongs δ κ)
    (hc : groundCountableBounds w δ)
    (hf : groundPrefixStage P R T C w δ Q Z b F)
    {f : hg.Extension ho.preorder}
    {z : (hg.project ho.preorder hf.proj).Extension hf.order.preorder}
    (hz : GroundRealTrace hg ho (hg.project ho.preorder hf.proj) hf.order w f z) :
    ∃ β, belongs β δ ∧ ∀ Q' Z' b' F',
      (hβ : groundPrefixStage P R T C w β Q' Z' b' F') →
        ∃ z' : (hg.project ho.preorder hβ.proj).Extension hβ.order.preorder,
          GroundRealTrace hg ho (hg.project ho.preorder hβ.proj) hβ.order w f z' := by
  let _ := hg.zfc ho
  let hq := hg.project ho.preorder hf.proj
  let _ := hq.zfc hf.order
  obtain ⟨D,hD,_⟩ := ground_product w w
  have hDw : embeds D w := h.omega.indexSize.product (embeds.refl w) (embeds.refl w) hD
  obtain ⟨V,hV,hread⟩ := hq.bits_of_subset hf.order (hz.graph_trace hD).2.1
  have hmQ := hf.proj.masters ho.preorder hf.onto hm
  obtain ⟨q,hqg,U,V',hUP,hUw,hV',hagree,hpred⟩ :=
    hq.countable_bits hf.order.preorder hmQ hV hDw
  obtain ⟨β,hβ,hsupp⟩ := hf.histories.countable_support_cut h.omega hc hUP hUw
  refine ⟨β,hβ,?_⟩
  intro Q' Z' b' F' hβ'
  have hδκ : isSubset δ κ := h.second.cardinal.1.1 _ hδ
  have hβκ := hδκ β hβ
  have hβδ : isSubset β δ := h.second.cardinal.1.2 _ hδ _ hβ
  have hβt : transitiveSet β := h.second.cardinal.1.2 _ hβκ
  obtain ⟨J,hJ⟩ := hf.between hβ' h.omega h.alphabet ht hδκ hβδ hβt
  have hdep : ∀ i A, graphAt V' i A → groundDepends J A := by
    intro i A hA
    obtain ⟨B,hB,hBU⟩ := hpred i A hA
    exact hJ.depends_within ht hf.histories hf.relation hf.order.preorder hδκ hβt
      (hV'.2 i A hA) hB (fun p hp => hsupp p (hBU p hp))
  obtain ⟨J0,hJ0⟩ := hg.generic_value ho
  obtain ⟨Jq,hJq⟩ := hq.generic_value hf.order
  have hread' := hq.bits_transfer hf.order hV hV' hqg hagree hJq (hread Jq hJq)
  obtain ⟨V0,hV0,htrans⟩ := hf.proj.lift_bits ho.preorder hV'
  obtain ⟨f0,hf0,_⟩ := ground_read_bits (hg.embed ho D) J0 (hg.embed ho V0)
  have htrace := htrans.trace hf.proj ho hf.order hg hV0 hV' hJ0 hJq hf0 hread'
  have he : f0 = f := htrace.symm.unique (hz.graph_trace hD).symm
  have hat := htrans.at_shorter_stage hf hJ.restrict hh hβδ hV0 hV' hdep
  have hF' : functionOn F' P := ⟨Q',hβ'.proj.graph⟩
  obtain ⟨Vβ,hVβ,htransβ⟩ := hβ'.project_bits_on ho.preorder hV0
    (fun i A hA p q a hp hq => hat i A hA p q a (hF'.domain hp) (hF'.domain hq)
      (hβ'.restrict.2 _ _ hp) (hβ'.restrict.2 _ _ hq))
  let hb := hg.project ho.preorder hβ'.proj
  let _ := hb.zfc hβ'.order
  obtain ⟨Jβ,hJβ⟩ := hb.generic_value hβ'.order
  obtain ⟨z',hz',_⟩ := ground_read_bits (hb.embed hβ'.order D) Jβ (hb.embed hβ'.order Vβ)
  have htraceβ := htransβ.trace hβ'.proj ho hβ'.order hg hV0 hVβ hJ0 hJβ (he ▸ hf0) hz'
  obtain ⟨hfun,heq⟩ := hg.function_of_trace ho hb hβ'.order hD htraceβ.2.1 htraceβ.2.2 hz.1
  exact ⟨z',hz.1,hfun,heq⟩

theorem GroundRealStageSystem.continuous
    {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
    {B S : hg.Extension ho.preorder} (hS : GroundRealStageSystem hg ho T C w K κ B S)
    (h : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ)
    (hm : groundMasterSupply P R w) (hδ : belongs δ κ)
    (hc : groundCountableBounds w δ) : groundStageContinuousAt S (hg.embed ho δ) := by
  let _ := hg.zfc ho
  intro E hδE f hfE
  obtain ⟨Q,Z,b,F,hf⟩ := h.prefixStage ht hh hr hδ
  obtain ⟨z,hz⟩ := (hS.realizes δ E hδE Q Z b F hf f).mp hfE
  obtain ⟨β,hβ,he⟩ := hg.prefix_real_limit ho h ht hh hm hδ hc hf hz
  have hβκ := h.second.cardinal.1.1 _ hδ _ hβ
  obtain ⟨Eβ,hβE,_⟩ := hS.graph.entry ((hg.embed_mem ho β κ).mpr hβκ)
  obtain ⟨Q',Z',b',F',hβ'⟩ := h.prefixStage ht hh hr hβκ
  exact ⟨hg.embed ho β,(hg.embed_mem ho β δ).mpr hβ,Eβ,hβE,
    (hS.realizes β Eβ hβE Q' Z' b' F' hβ' f).mpr (he Q' Z' b' F' hβ')⟩

end Michael.Internal
