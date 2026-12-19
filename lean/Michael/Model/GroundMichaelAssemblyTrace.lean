module

public import Michael.Model.GroundMichaelAssemblyTable
public import Michael.Model.GroundMichaelAssemblyGeneric

/-! # Reflecting any rank to all sufficiently closed prefix extensions

Read a small family of names at each stage, project all the rank tables to
one common prefix, and take their union *inside* that prefix. No local
definability of the original rank is assumed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
  {P R t w W K κ I C T L : M} {G : Set M}
  {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {B ρ : hg.Extension ho.preorder}

set_option maxHeartbeats 3000000 in
theorem groundLabeled.rank_trace (hl : groundLabeled T C K w κ L)
    (h : groundIndexSystem w W K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (hp : groundProper P R w)
    (hc : groundChainBound P R K)
    (hB : baireSpace B (hg.embed ho w))
    (hρ : functionGraph ρ B (hg.embed ho κ)) :
    ∃ θ, functionGraph θ κ κ ∧
      ∀ δ, belongs δ κ → groundCountableBounds w δ → groundClosedFunction θ δ →
      ∀ Q S q π, (hf : groundPrefixStage P R T C w δ Q S q π) →
        let hq := hg.project ho.preorder hf.proj
        ∃ U : hq.Extension hf.order.preorder,
          ∀ u x, GroundRealTrace hq hf.order hg ho w u x → ∀ α : M,
            (graphAt U u (hq.embed hf.order α) ↔ graphAt ρ x (hg.embed ho α)) := by
  let _ := hg.zfc ho
  obtain ⟨X,hX,hXw⟩ := h.omega.indexSize.2
  have hwK : embeds w K := embeds.subset (h.first.cardinal.1.1 _ (h.first.above h.omega.ordinal))
  obtain ⟨E,hE,hEY⟩ := hl.stage_families h ht hh hr ho.preorder hp hXw
  obtain ⟨r,rfl⟩ := hg.interpret_surjective ho.preorder ρ
  obtain ⟨F,hF,hFY⟩ := h.rank_name_stages ht hh hr ho hc (hXw.trans hwK) hE
    (fun i Y hiY => ⟨(hEY i Y hiY).2,fun V hV => ((hEY i Y hiY).1.2 V hV).1⟩) r
  obtain ⟨θ,hθ,hcut⟩ := hF.rank_packet_cuts hFY
  refine ⟨θ,hθ,?_⟩
  intro δ hδ hcof hcl Q S q π hf
  let hq := hg.project ho.preorder hf.proj
  let _ := hq.zfc hf.order
  have hδo := h.second.cardinal.1.member hδ
  have hδκ := h.second.cardinal.1.1 δ hδ
  obtain ⟨Z,hZ,hZt⟩ := hF.projected_rank_tables hFY hθ hcut ho hf hδo hδκ hcl
  obtain ⟨U,hU⟩ := hf.order.family_union hZ (by
    intro i z hiz
    obtain ⟨_,_,_,_,hz⟩ := hZt i z hiz
    exact hz.name) hq
  obtain ⟨J,hJ⟩ := hg.generic_value ho
  refine ⟨U,?_⟩
  intro u x hx α
  have row (i : M) (hi : belongs i δ) (z : GroundName Q) (hiz : graphAt Z i z.val) :
      graphAt (hq.interpret hf.order.preorder z) u (hq.embed hf.order α) ↔
        (∀ Q' S' q' π', (hi' : groundPrefixStage P R T C w i Q' S' q' π') →
          ∃ y, GroundRealTrace hg ho (hg.project ho.preorder hi'.proj) hi'.order w x y) ∧
          graphAt (hg.interpret ho.preorder r) x (hg.embed ho α) := by
    obtain ⟨a,Y,hia,hiY,hz⟩ := hZt i z.val hiz
    obtain ⟨Y',hiY',ha⟩ := hFY i a hia
    obtain rfl := hE.single hiY hiY'
    have hY := (hEY i Y hiY).1
    obtain ⟨D,hD,_⟩ := ground_read_reals (hg.embed ho X) J (hg.embed ho Y) (hg.embed ho w)
    rw [hz.rank_iff (hf := hf.proj) (hs := hf.order) ha h.second.cardinal.1 hX (fun V hV => (hY.2 V hV).1)
      hJ hD hB hρ hx.symm α]
    refine and_congr_left fun _ => ⟨?_,?_⟩
    · intro hmem Q' S' q' π' hi'
      exact (hD.prefix_iff hi' hh ho hg hX hY hJ x).mp hmem
    · intro hall
      obtain ⟨Q',S',q',π',hi'⟩ := h.prefixStage ht hh hr (hδκ i hi)
      exact (hD.prefix_iff hi' hh ho hg hX hY hJ x).mpr (hall Q' S' q' π' hi')
  constructor
  · rintro ⟨p,hpU,hp'⟩
    obtain ⟨i,hi,z,hiz,hpz⟩ := (hU p).mp hpU
    exact ((row i hi z hiz).mp ⟨p,hpz,hp'⟩).2
  · intro hα
    obtain ⟨i,hi,hxi⟩ := hg.prefix_real_limit ho h ht hh (hp.masters h.omega) hδ hcof hf hx.symm
    obtain ⟨z,hiz,_⟩ := hZ.entry hi
    obtain ⟨_,_,_,_,hz⟩ := hZt i z hiz
    let zn : GroundName Q := ⟨z,hz.name⟩
    obtain ⟨p,hpz,hp'⟩ := (row i hi zn hiz).mpr ⟨hxi,hα⟩
    exact ⟨p,(hU p).mpr ⟨i,hi,zn,hiz,hpz⟩,hp'⟩

/-- One ground closure function works for every threshold simultaneously.
The rank is the actual function of the final extension. -/
theorem groundSumIteration.high_traces
    (ht : groundSumIteration w K κ C T P R t)
    (h : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hB : baireSpace B (hg.embed ho w))
    (hρ : functionGraph ρ B (hg.embed ho κ)) :
    ∃ θ, functionGraph θ κ κ ∧
      ∀ δ, belongs δ κ → groundCountableBounds w δ → groundClosedFunction θ δ →
      ∀ Q S q π, (hf : groundPrefixStage P R T C w δ Q S q π) →
        ∀ j : M, groundHighTrace hg ho hf.proj hf.order w ρ (hg.embed ho j) := by
  obtain ⟨L,hl⟩ := ht.1.labels ht.2.1
  obtain ⟨θ,hθ,hread⟩ := hl.rank_trace h ht.1 ht.2.2.1 ht.2.2.2.1 hp (ht.chain h hp) hB hρ
  refine ⟨θ,hθ,?_⟩
  intro δ hδ hcof hcl Q S q π hf j
  obtain ⟨U,hU⟩ := hread δ hδ hcof hcl Q S q π hf
  exact groundHighTrace.of_relation (r := U) hB hρ (fun z x hx α _ => hU z x hx α) j

end Michael.Internal
