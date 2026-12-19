module

public import Michael.Forcing.GroundStageRank
public import Michael.Forcing.GroundPrefixInclusion
public import Michael.Forcing.GroundFamilyCapture

/-! # A small increasing sequence of the prefix real sets -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w W K κ I C T L : M} {G : Set M}

structure GroundRealStageSystem (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (T C w K κ : M) (B S : hg.Extension ho.preorder) : Prop where
  graph : functionOn S (hg.embed ho κ)
  small : ∀ i E, graphAt S (hg.embed ho i) E → isSubset E B ∧ embeds E (hg.embed ho K)
  realizes : ∀ i E, graphAt S (hg.embed ho i) E →
    ∀ Q Z b F, (hf : groundPrefixStage P R T C w i Q Z b F) →
      ∀ f, belongs f E ↔
        ∃ z : (hg.project ho.preorder hf.proj).Extension hf.order.preorder,
          GroundRealTrace hg ho (hg.project ho.preorder hf.proj) hf.order w f z

theorem groundLabeled.real_stage_system (hl : groundLabeled T C K w κ L)
    (h : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ)
    (ho : forcingOrder P R t) (hp : groundProper P R w) (hg : GroundGeneric P R G)
    {B : hg.Extension ho.preorder} (hB : baireSpace B (hg.embed ho w)) :
    ∃ S, GroundRealStageSystem hg ho T C w K κ B S := by
  obtain ⟨S,hS,he⟩ := hl.real_stages h ht hh hr ho hp hg hB
  exact ⟨S,hS,fun i E hiE => ⟨(he i E hiE).1,(he i E hiE).2.1⟩,
    fun i E hiE => (he i E hiE).2.2⟩

namespace GroundRealStageSystem

variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {B S : hg.Extension ho.preorder} (hS : GroundRealStageSystem hg ho T C w K κ B S)

include hS

theorem smallStages : groundSmallStages S B (hg.embed ho K) (hg.embed ho κ) := by
  let _ := hg.zfc ho
  refine ⟨hS.graph,?_⟩
  intro i E hiE
  obtain ⟨i,_,rfl⟩ := (hg.belongs_embed_iff ho i κ).mp (hS.graph.domain hiE)
  exact hS.small i E hiE

theorem monotone (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) {i j : M} {E D : hg.Extension ho.preorder}
    (hij : isSubset i j) (hiE : graphAt S (hg.embed ho i) E)
    (hjD : graphAt S (hg.embed ho j) D) : isSubset E D := by
  let _ := hg.zfc ho
  have hi := (hg.embed_mem ho i κ).mp (hS.graph.domain hiE)
  have hj := (hg.embed_mem ho j κ).mp (hS.graph.domain hjD)
  obtain ⟨Q1,S1,b1,F1,h1⟩ := h.prefixStage ht hh hr hi
  obtain ⟨Q2,S2,b2,F2,h2⟩ := h.prefixStage ht hh hr hj
  obtain ⟨A,hA,_⟩ := ground_product w w
  intro f hf
  obtain ⟨z,hz⟩ := (hS.realizes i E hiE Q1 S1 b1 F1 h1 f).mp hf
  exact (hS.realizes j D hjD Q2 S2 b2 F2 h2 f).mpr
    (hg.prefix_real_mono ho hh hA h1 h2 hij hz)

theorem capture (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (hc : groundChainBound P R K)
    (hB : baireSpace B (hg.embed ho w)) {A : hg.Extension ho.preorder}
    (hAB : isSubset A B) (hAK : embeds A (hg.embed ho K)) :
    ∃ i, belongs i κ ∧ ∀ j, belongs j κ → isSubset i j →
      ∀ E, graphAt S (hg.embed ho j) E → isSubset A E := by
  obtain ⟨i,hi,he⟩ := h.family_capture ht hh hr ho hc hg hAK
    (fun f hf => (hB f).mp (hAB f hf))
  refine ⟨i,hi,?_⟩
  intro j hj hij E hjE f hfA
  obtain ⟨Q,Z,b,F,hf⟩ := h.prefixStage ht hh hr hj
  obtain ⟨z,hzf,hze⟩ := he j hj hij Q Z b F hf f hfA
  exact (hS.realizes j E hjE Q Z b F hf f).mpr
    ⟨z,(hB f).mp (hAB f hfA),hzf,hze⟩

theorem cover (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (hc : groundChainBound P R K)
    (hB : baireSpace B (hg.embed ho w)) {f : hg.Extension ho.preorder}
    (hfB : belongs f B) :
    ∃ i, belongs i κ ∧ ∃ E, graphAt S (hg.embed ho i) E ∧ belongs f E := by
  let _ := hg.zfc ho
  have hff := (hB f).mp hfB
  obtain ⟨i,hi,he⟩ := h.real_capture ht hh hr ho hc hg hff
  obtain ⟨E,hiE,_⟩ := hS.graph.entry ((hg.embed_mem ho i κ).mpr hi)
  obtain ⟨Q,Z,b,F,hf⟩ := h.prefixStage ht hh hr hi
  obtain ⟨z,hzf,hze⟩ := he i hi (fun _ h => h) Q Z b F hf
  exact ⟨i,hi,E,hiE,(hS.realizes i E hiE Q Z b F hf f).mpr ⟨z,hff,hzf,hze⟩⟩

end GroundRealStageSystem
end Michael.Internal
