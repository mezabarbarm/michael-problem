module

public import Michael.Model.GroundMichaelAssemblyTrace

/-! # The two compact hypotheses without any mention of ranks or stage systems

In the first clause only families actually in the prefix are tested. The
second clause requires the same compact set for domination and the gap
property. Branches in both clauses range over the final extension.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {P R t w W K κ I C T : M} {G : Set M}
  {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {B S : hg.Extension ho.preorder}

def prefixCompactCuts (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (T C w κ : M) (B : hg.Extension ho.preorder) : Prop :=
  let u := hg.embed ho w
  (∀ a, groundMonPlus u a →
    groundHitsOldCuts w κ fun δ => ∃ Q Z q π, ∃ hf : groundPrefixStage P R T C w δ Q Z q π,
      let hq := hg.project ho.preorder hf.proj
      let tr := GroundRealTrace hq hf.order hg ho w
      ∃ d D, tr d a ∧ isSubset D B ∧ baireCompact D B u ∧
        (∀ y, belongs y D → ∃ f, (∃ z, tr z f) ∧ groundEventuallyLE y f u) ∧
        ∀ Y, groundInsertionFamily (hq.embed hf.order w) d Y →
          ∃ z, belongs z Y ∧ ∃ x, tr z x ∧ ∃ y, belongs y D ∧ groundEventuallyLE x y u) ∧
  (groundHitsOldCuts w κ fun δ => ∃ Q Z q π, ∃ hf : groundPrefixStage P R T C w δ Q Z q π,
    let tr := GroundRealTrace (hg.project ho.preorder hf.proj) hf.order hg ho w
    ∃ D, isSubset D B ∧ baireCompact D B u ∧
      (∀ y, belongs y D → groundUltraMono y) ∧
      (∀ y, belongs y D → ∃ a, (∃ z, tr z a) ∧ groundMonPlus u a ∧
        ∀ f, (∃ z, tr z f) → groundBairePlus u f → groundGap u y a f) ∧
      (∀ x, (∃ z, tr z x) → ∃ y, belongs y D ∧ groundEventuallyLE x y u))

theorem GroundRealStageSystem.old_iff
    (hS : GroundRealStageSystem hg ho T C w K κ B S)
    {δ Q Z q π : M} {E : hg.Extension ho.preorder}
    (hE : graphAt S (hg.embed ho δ) E)
    (hf : groundPrefixStage P R T C w δ Q Z q π) (x : hg.Extension ho.preorder) :
    belongs x E ↔ ∃ z, GroundRealTrace (hg.project ho.preorder hf.proj) hf.order hg ho w z x := by
  rw [hS.realizes δ E hE Q Z q π hf x]
  exact ⟨fun ⟨z,hz⟩ => ⟨z,hz.symm⟩, fun ⟨z,hz⟩ => ⟨z,hz.symm⟩⟩

variable [Countable M]

set_option maxHeartbeats 2000000 in
theorem prefixCompactCuts.reflect (hc : prefixCompactCuts hg ho T C w κ B)
    (ht : groundSumIteration w K κ C T P R t)
    (h : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hB : baireSpace B (hg.embed ho w)) (hS : GroundRealStageSystem hg ho T C w K κ B S) :
    GroundRealStageSystem.oldCompactCuts hg ho w κ B S := by
  let _ := hg.zfc ho
  constructor
  · intro ρ hρ a ha F hF
    obtain ⟨θ,hθ,hread⟩ := ht.high_traces h hp hB hρ.1
    obtain ⟨L,hL,hmaj⟩ := hF.pair_majorant hθ h.second h.size
    obtain ⟨δ,hδ,hcof,hcl,Q,Z,q,π,hf,d,D,hd,hDB,hD,hslow,hins⟩ := hc.1 a ha L hL
    have hδκ := h.second.cardinal.1.1 δ hδ
    have hδt := (h.second.cardinal.1.member hδ).1
    have cF : groundClosedFunction F δ := hcl.of_majorant hL hδκ hδt
      (fun i j hij => (hmaj i j hij).1)
    have cθ : groundClosedFunction θ δ := hcl.of_majorant hL hδκ hδt
      (fun i j hij => (hmaj i j hij).2)
    obtain ⟨E,hE,_⟩ := hS.graph.entry ((hg.embed_mem ho δ κ).mpr hδ)
    have hmem := hS.old_iff hE hf
    refine ⟨δ,hδ,hcof,cF,E,D,hE,(hmem a).mpr ⟨d,hd⟩,hDB,hD,?_,?_⟩
    · intro y hy
      obtain ⟨f,hf',hyf⟩ := hslow y hy
      exact ⟨f,(hmem f).mpr hf',hyf⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := (hg.belongs_embed_iff ho i δ).mp hi
      exact (hread δ hδ hcof cθ Q Z q π hf j).insert hd hmem hins
  · intro F hF
    obtain ⟨δ,hδ,hcof,hcl,Q,Z,q,π,hf,D,hDB,hD,hmono,hgap,hdom⟩ := hc.2 F hF
    obtain ⟨E,hE,_⟩ := hS.graph.entry ((hg.embed_mem ho δ κ).mpr hδ)
    have hmem := hS.old_iff hE hf
    refine ⟨δ,hδ,hcof,hcl,E,D,hE,hDB,hD,hmono,?_,?_⟩
    · intro y hy
      obtain ⟨a,ha,hap,he⟩ := hgap y hy
      exact ⟨a,(hmem a).mpr ha,hap,fun f hfe => he f ((hmem f).mp hfe)⟩
    · exact fun x hx => hdom x ((hmem x).mp hx)

/-- Rank-free interface for the final model. Properness and the two
stationary compact statements remain genuine mathematical hypotheses. -/
theorem groundSumIteration.conclusion_of_prefix_compacts
    (ht : groundSumIteration w K κ C T P R t)
    (h : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hc : ∀ G (hg : GroundGeneric P R G),
      let ho := ht.2.2.2.2.2
      ∀ B : hg.Extension ho.preorder, baireSpace B (hg.embed ho w) →
        prefixCompactCuts hg ho T C w κ B) :
    groundConclusion P R t := by
  apply ht.conclusion_of_old_compacts h hp
  intro G hg ho' B S hB hS
  exact (hc G hg B hB).reflect ht h hp hB hS

end Michael.Internal
