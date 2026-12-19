module

public import Michael.Model.GroundMichaelAssembly
public import Michael.Model.GroundSumContinuum
public import Michael.Forcing.GroundRankReflection

/-! # Reduction of the order theorem to compacta on old closed cuts

The function specifying a cut may come from the final model. We show that
it suffices to test the two compact properties at cuts closed under an
arbitrary *ground* function. Continuity, cofinality preservation, capture,
bounds, and exclusion of ranks are consequences, not extra hypotheses.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]

def groundHitsOldCuts (w κ : M) (D : M → Prop) : Prop :=
  ∀ F, functionGraph F κ κ → ∃ δ, belongs δ κ ∧ groundCountableBounds w δ ∧
    groundClosedFunction F δ ∧ D δ

variable [M ⊨ ZFC.theory] {P R t w W K κ I C T : M} {G : Set M}

namespace GroundRealStageSystem

variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {B S : hg.Extension ho.preorder}

def oldCompactCuts (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (w κ : M) (B S : hg.Extension ho.preorder) : Prop :=
  let u := hg.embed ho w
  let k := hg.embed ho κ
  (∀ ρ, groundRankData ρ B u k → ∀ a, groundMonPlus u a →
    groundHitsOldCuts w κ fun δ => ∃ E D, graphAt S (hg.embed ho δ) E ∧ belongs a E ∧
      isSubset D B ∧ baireCompact D B u ∧
      (∀ y, belongs y D → ∃ f, belongs f E ∧ groundEventuallyLE y f u) ∧
      ∀ i, belongs i (hg.embed ho δ) →
        (∀ q, belongs q E → groundBairePlus u q →
          ∃ x, belongs x E ∧ groundGapHigh ρ u a i q x) →
        ∃ x, belongs x E ∧ ∃ y, belongs y D ∧ groundEventuallyLE x y u ∧
          ∃ α, graphAt ρ x α ∧ isSubset i α) ∧
  (groundHitsOldCuts w κ fun δ => ∃ E D, graphAt S (hg.embed ho δ) E ∧
    isSubset D B ∧ baireCompact D B u ∧
    (∀ y, belongs y D → groundUltraMono y) ∧
    (∀ y, belongs y D → ∃ a, belongs a E ∧ groundMonPlus u a ∧
      ∀ q, belongs q E → groundBairePlus u q → groundGap u y a q) ∧
    (∀ x, belongs x E → ∃ y, belongs y D ∧ groundEventuallyLE x y u))

variable [Countable M]

theorem transfer_cuts (hS : GroundRealStageSystem hg ho T C w K κ B S)
    (ht : groundSumIteration w K κ C T P R t)
    (h : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    {D : M → Prop} (hd : groundHitsOldCuts w κ D)
    {f : hg.Extension ho.preorder} (hf : functionGraph f (hg.embed ho κ) (hg.embed ho κ)) :
    ∃ δ, belongs (hg.embed ho δ) (hg.embed ho κ) ∧
      groundCountableBounds (hg.embed ho w) (hg.embed ho δ) ∧
      groundClosedFunction f (hg.embed ho δ) ∧ groundStageContinuousAt S (hg.embed ho δ) ∧ D δ := by
  let _ := hg.zfc ho
  obtain ⟨F,hF,hbound⟩ := hg.function_majorant ho (ht.chain h hp) h.second h.size hf
  obtain ⟨δ,hδ,hc,hcl,hd⟩ := hd F hF
  have hm := hp.masters h.omega
  refine ⟨δ,(hg.embed_mem ho δ κ).mpr hδ,hg.embed_countableBounds ho h.omega hm hc,?_,
    hS.continuous h ht.1 ht.2.2.1 ht.2.2.2.1 hm hδ hc,hd⟩
  intro x y hx hxy
  obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x δ).mp hx
  obtain ⟨z,_,hxz,_⟩ := hF.2 x (h.second.cardinal.1.1 δ hδ x hx0)
  have hzδ := (hg.embed_mem ho z δ).mpr (hcl x z hx0 hxz)
  exact ((hg.embed_ordinal ho δ).mpr (h.second.cardinal.1.member hδ)).1
    (hg.embed ho z) hzδ y (hbound x z hxz y hxy)

theorem rank_of_old_compacts (hS : GroundRealStageSystem hg ho T C w K κ B S)
    (ht : groundSumIteration w K κ C T P R t)
    (h : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hB : baireSpace B (hg.embed ho w)) (hc : oldCompactCuts hg ho w κ B S) :
    groundRankPrinciple (hg.Extension ho.preorder) := by
  let _ := hg.zfc ho
  obtain ⟨hw,hK,hκ⟩ := hg.first_two_hartogs ho h.omega h.first h.second (ht.preserves h hp)
  refine groundRankPrinciple.of_compact_cuts hw hB hK hκ (hg.embed_indexSize ho h.size)
    (ht.baire_bound h hp ho hg hB) hS.smallStages
    (hS.covers h ht.1 ht.2.2.1 ht.2.2.2.1 (ht.chain h hp) hB)
    (hS.increasing h ht.1 ht.2.2.1 ht.2.2.2.1) ?_ ?_
  · intro ρ hρ a ha f hf
    obtain ⟨δ,hδ,hcf,hcl,hcont,E,D,hE,he⟩ :=
      hS.transfer_cuts ht h hp (hc.1 ρ hρ a ha) hf
    exact ⟨_,E,D,hδ,hcf,hcl,hcont,hE,he⟩
  · intro f hf
    obtain ⟨δ,hδ,hcf,hcl,hcont,E,D,hE,he⟩ := hS.transfer_cuts ht h hp hc.2 hf
    exact ⟨_,E,D,hδ,hcf,hcl,hcont,hE,he⟩

end GroundRealStageSystem

/-- Two remaining inputs: properness of this order and the two compact
conclusions on old cuts in every generic. No rank or boundedness conclusion
is assumed. -/
theorem groundSumIteration.conclusion_of_old_compacts [Countable M]
    (ht : groundSumIteration w K κ C T P R t)
    (h : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hc : ∀ G (hg : GroundGeneric P R G),
      let ho := ht.2.2.2.2.2
      ∀ B S : hg.Extension ho.preorder, baireSpace B (hg.embed ho w) →
        GroundRealStageSystem hg ho T C w K κ B S →
        GroundRealStageSystem.oldCompactCuts hg ho w κ B S) :
    groundConclusion P R t := by
  let ho := ht.2.2.2.2.2
  apply ht.conclusion_of_rank h hp
  have hf := (groundForces_iff_generics ho.preorder ho.2.2.2.1 groundRankPrincipleF default).mpr
    (fun G hg _ => by
      let _ := hg.zfc ho
      rw [Unique.eq_default (hg.interpret ho.preorder ∘ (default : Fin 0 → GroundName P))]
      apply (realize_groundRankPrinciple _).mpr
      obtain ⟨B,hB,_⟩ := ground_functions (hg.embed ho w) (hg.embed ho w)
      obtain ⟨L,hl⟩ := ht.1.labels ht.2.1
      obtain ⟨S,hS⟩ := hl.real_stage_system h ht.1 ht.2.2.1 ht.2.2.2.1 ho hp hg (B := B) hB
      exact hS.rank_of_old_compacts ht h hp hB (hc G hg B S hB hS))
  rw [Unique.eq_default (Subtype.val ∘ (default : Fin 0 → GroundName P))] at hf
  exact hf

end Michael.Internal
