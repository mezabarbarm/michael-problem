module

public import Michael.Forcing.GroundRealStageContinuity
public import Michael.Forcing.GroundStageCofinal

/-! # Simultaneous lower and cofinal rank bounds at a common old cut -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w W K κ I C T α : M} {G : Set M}

theorem GroundGeneric.embed_indexSize (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hk : groundIndexSize K) : groundIndexSize (hg.embed ho K) := by
  obtain ⟨⟨a,b,ha,hb,hne⟩,D,hD,hDK⟩ := hk
  exact ⟨⟨hg.embed ho a,hg.embed ho b,(hg.embed_mem ho a K).mpr ha,
    (hg.embed_mem ho b K).mpr hb,fun e => hne (hg.embed_injective ho e)⟩,
    hg.embed ho D,hg.embed_product ho hD,hg.embed_embeds ho hDK⟩

namespace GroundRealStageSystem

variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {B S : hg.Extension ho.preorder} (hS : GroundRealStageSystem hg ho T C w K κ B S)

include hS

theorem increasing (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) : groundIncreasingStages S := by
  let _ := hg.zfc ho
  intro i j E D hiE hjD hij
  obtain ⟨i,_,rfl⟩ := (hg.belongs_embed_iff ho i κ).mp (hS.graph.domain hiE)
  obtain ⟨j,_,rfl⟩ := (hg.belongs_embed_iff ho j κ).mp (hS.graph.domain hjD)
  exact hS.monotone h ht hh hr ((hg.embed_subset ho i j).mp hij) hiE hjD

theorem covers (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (hc : groundChainBound P R K)
    (hB : baireSpace B (hg.embed ho w)) : groundStageCover S B (hg.embed ho κ) := by
  intro f hf
  obtain ⟨i,hi,E,hiE,hfE⟩ := hS.cover h ht hh hr hc hB hf
  exact ⟨hg.embed ho i,(hg.embed_mem ho i κ).mpr hi,E,hiE,hfE⟩

variable [Countable M]

theorem rank_reflection (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (hc : groundChainBound P R K)
    (hm : groundMasterSupply P R w) (hpres : groundCardinalPreservation P R t)
    (hα : belongs α κ) (hB : baireSpace B (hg.embed ho w))
    {ρ : hg.Extension ho.preorder} (hρ : groundRankData ρ B (hg.embed ho w) (hg.embed ho κ)) :
    ∃ δ : M, belongs δ κ ∧ belongs α δ ∧ groundCountableBounds w δ ∧
      groundCountableBounds (hg.embed ho w) (hg.embed ho δ) ∧
      ∃ E, graphAt S (hg.embed ho δ) E ∧
        (∀ x a, belongs x E → graphAt ρ x a → belongs a (hg.embed ho δ)) ∧
        (∀ i, belongs i (hg.embed ho δ) → ∃ x, belongs x E ∧
          ∃ a, graphAt ρ x a ∧ isSubset i a) := by
  let _ := hg.zfc ho
  obtain ⟨_,_,hκ⟩ := hg.first_two_hartogs ho h.omega h.first h.second hpres
  have hk := hg.embed_indexSize ho h.size
  obtain ⟨F₁,hF₁,hbound⟩ := hS.smallStages.rank_bounds hρ.1 hκ hk
  obtain ⟨F₂,hF₂,hhigh⟩ := (hS.covers h ht hh hr hc hB).rank_stages hρ.2.2.1
  obtain ⟨F,hF,hmajor⟩ := hF₁.pair_majorant hF₂ hκ hk
  obtain ⟨δ,hδ,hαδ,hcof,hcof',hclosed⟩ :=
    hg.closed_function_cut_above ho h.omega h.first h.second h.size hα hc hm hF
  have hδ' := (hg.embed_mem ho δ κ).mpr hδ
  have hδo := (hg.embed_ordinal ho δ).mpr (h.second.cardinal.1.member hδ)
  have hδκ := hκ.cardinal.1.1 _ hδ'
  have hc₁ : groundClosedFunction F₁ (hg.embed ho δ) :=
    groundClosedFunction.of_majorant hclosed hF hδκ hδo.1
      (fun i j hij => (hmajor i j hij).1)
  have hc₂ : groundClosedFunction F₂ (hg.embed ho δ) :=
    groundClosedFunction.of_majorant hclosed hF hδκ hδo.1
      (fun i j hij => (hmajor i j hij).2)
  obtain ⟨E,hE,_⟩ := hS.graph.entry hδ'
  refine ⟨δ,hδ,hαδ,hcof,hcof',E,hE,?_,?_⟩
  · exact groundStageRankBound.reflected_below hF₁ hbound hκ.cardinal.1 hδ' hc₁
      (hS.continuous h ht hh hr hm hδ hcof) E hE
  · intro i hi
    obtain ⟨x,hx,a,hxa,hia⟩ := groundStageHigh.reflected hF₂ hhigh hS.graph
      (hS.increasing h ht hh hr) hκ.cardinal.1 hδ' hc₂ hE i hi
    exact ⟨x,hx,a,hxa,(hκ.cardinal.1.member (hρ.1.value ((hS.small δ E hE).1 x hx) hxa)).1 i hia⟩

end GroundRealStageSystem
end Michael.Internal
