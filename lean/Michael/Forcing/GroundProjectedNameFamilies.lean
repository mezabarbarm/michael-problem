module

public import Michael.Forcing.GroundNamedBits
public import Michael.Forcing.GroundStageValues
public import Michael.Forcing.GroundPrefixInclusion

/-! # One internal family of prefix names for localized bit tables -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b F T C w β X Y A V W : M}

theorem groundPrefixStage.named_bit_family
    (hf : groundPrefixStage P R T C w β Q S b F)
    (ho : preorderOn P R) (hA : functionOn A Y)
    (hv : ∀ a V, graphAt A a V → groundBits P R X V ∧ groundAtBits P β V) :
    ∃ Z, functionOn Z Y ∧ ∀ a z, graphAt Z a z →
      ∃ V W, graphAt A a V ∧ groundBits Q S X W ∧
        groundBitTransport F V W ∧ groundBitName Q b X W z := by
  let φ : Code 10 := exQ (exQ (graphAtF 0 8 10 ⊓
    (groundBitsF 3 4 7 11 ⊓ (groundBitTransportF 5 10 11 ⊓ groundBitNameF 3 6 7 11 9))))
  have eq (a z : M) :
      φ.Realize default (Fin.snoc (Fin.snoc ![A,P,R,Q,S,F,b,X] a) z) ↔
        ∃ V W, graphAt A a V ∧ groundBits Q S X W ∧
          groundBitTransport F V W ∧ groundBitName Q b X W z := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundBits,realize_groundBitTransport,realize_groundBitName]
    rfl
  obtain ⟨Z,hZ,he⟩ := ground_uniformize Y φ ![A,P,R,Q,S,F,b,X] (by
    intro a ha
    obtain ⟨V,haV,_⟩ := hA.entry ha
    obtain ⟨hV,hat⟩ := hv a V haV
    have hF : functionOn F P := ⟨Q,hf.proj.graph⟩
    obtain ⟨W,hW,hVW⟩ := hf.project_bits_on ho hV
      (fun i D hD p q c hp hq => hat i D hD p q c (hF.domain hp) (hF.domain hq)
        (hf.restrict.2 _ _ hp) (hf.restrict.2 _ _ hq))
    obtain ⟨z,hz⟩ := ground_bits_name hf.order hW
    exact ⟨z,(eq a z).mpr ⟨V,W,haV,hW,hVW,hz⟩⟩)
  simp only [eq] at he
  exact ⟨Z,hZ,he⟩

theorem groundNamedBits.projected_trace {x : GroundName P} {z : GroundName Q}
    (hx : groundNamedBits P R t X x.val V) (hz : groundBitName Q b X W z.val)
    (hW : groundBits Q S X W) (htrans : groundBitTransport F V W)
    (hf : GroundProjection F P R Q S) (ho : forcingOrder P R t) (hs : forcingOrder Q S b)
    {G : Set M} (hg : GroundGeneric P R G)
    (hX : isSubset (hg.interpret ho.preorder x) (hg.embed ho X)) :
    GroundSetTrace hg ho (hg.project ho.preorder hf) hs X
      (hg.interpret ho.preorder x) ((hg.project ho.preorder hf).interpret hs.preorder z) := by
  let hq := hg.project ho.preorder hf
  obtain ⟨J,hJ⟩ := hg.generic_value ho
  obtain ⟨Jq,hJq⟩ := hq.generic_value hs
  exact htrans.trace hf ho hs hg hx.1 hW hJ hJq (hx.read ho hg hX hJ)
    (hz.read_bits hW hs hq hJq)

theorem groundIndexSystem.name_family_capture {B K κ I N : M}
    (h : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ)
    (ho : forcingOrder P R t) (hc : groundChainBound P R K)
    (hX : embeds X K) (hY : embeds Y K) (hN : functionOn N Y)
    (hn : ∀ a x, graphAt N a x → groundName P x) :
    ∃ i, belongs i κ ∧ ∀ j, belongs j κ → isSubset i j →
      ∀ Q S b F, (hf : groundPrefixStage P R T C w j Q S b F) →
        ∃ Z, functionOn Z Y ∧ ∀ a z, graphAt Z a z → ∃ hz : groundName Q z,
          ∀ x, (hax : graphAt N a x) → ∀ {G : Set M} (hg : GroundGeneric P R G),
            isSubset (hg.interpret ho.preorder ⟨x,hn a x hax⟩) (hg.embed ho X) →
              GroundSetTrace hg ho (hg.project ho.preorder hf.proj) hf.order X
                (hg.interpret ho.preorder ⟨x,hn a x hax⟩)
                ((hg.project ho.preorder hf.proj).interpret hf.order.preorder ⟨z,hz⟩) := by
  obtain ⟨A,i,hA,hi,he⟩ := h.named_bits_localize ht hh hr ho hc hX hY hN
  refine ⟨i,hi,?_⟩
  intro j hj hij Q S b F hf
  obtain ⟨Z,hZ,hproj⟩ := hf.named_bit_family ho.preorder hA (by
    intro a V haV
    obtain ⟨hat,x,hax,hx⟩ := he a V haV
    exact ⟨hx.1,hat.mono hij⟩)
  refine ⟨Z,hZ,?_⟩
  intro a z haz
  obtain ⟨V,W,haV,hW,htrans,hz⟩ := hproj a z haz
  refine ⟨hz.1,?_⟩
  intro x hax G hg hX'
  obtain ⟨_,x',hax',hx'⟩ := he a V haV
  have heq : x' = x := hN.single hax' hax
  subst x'
  exact hx'.projected_trace hz hW htrans hf.proj ho hf.order hg hX'

end Michael.Internal
