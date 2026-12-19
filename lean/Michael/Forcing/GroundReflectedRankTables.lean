module

public import Michael.Forcing.GroundProjectedRankTables
public import Michael.Forcing.GroundForcedClosure

/-! # A single ground family of prefix names at a closed cut -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R t Q S q π X w κ k r E F ρ δ T C : M}

theorem functionOn.projected_rank_tables (hF : functionOn F κ)
    (he : ∀ i a, graphAt F i a → ∃ Y, graphAt E i Y ∧ groundRankNameStage P R t X κ k r Y a)
    (hρ : functionGraph ρ κ κ)
    (hcuts : ∀ i β, graphAt ρ i β → ∃ a, graphAt F i a ∧ groundRankPacketCut a β)
    (ho : forcingOrder P R t) (hf : groundPrefixStage P R T C w δ Q S q π)
    (hδ : ordinalSet δ) (hδκ : isSubset δ κ) (hclosed : groundClosedFunction ρ δ) :
    ∃ Z, functionOn Z δ ∧ ∀ i z, graphAt Z i z →
      ∃ a Y, graphAt F i a ∧ graphAt E i Y ∧ groundRankProjectedStage P R t Q S q π X w Y a z := by
  let φ : Code 13 := exQ (exQ (graphAtF 9 11 13 ⊓
    (graphAtF 10 11 14 ⊓ groundRankProjectedStageF 0 1 2 3 4 5 6 7 8 14 13 12)))
  have eq (i z : M) :
      φ.Realize default (Fin.snoc (Fin.snoc ![P,R,t,Q,S,q,π,X,w,F,E] i) z) ↔
        ∃ a Y, graphAt F i a ∧ graphAt E i Y ∧
          groundRankProjectedStage P R t Q S q π X w Y a z := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundRankProjectedStage]
    rfl
  obtain ⟨Z,hZ,hZe⟩ := ground_uniformize δ φ ![P,R,t,Q,S,q,π,X,w,F,E] (by
    intro i hi
    obtain ⟨a,hia,_⟩ := hF.entry (hδκ i hi)
    obtain ⟨Y,hiY,ha⟩ := he i a hia
    obtain ⟨β,_,hiβ,_⟩ := hρ.2 i (hδκ i hi)
    obtain ⟨a',hia',hcut⟩ := hcuts i β hiβ
    have ea : a' = a := hF.single hia' hia
    subst a'
    obtain ⟨z,hz⟩ := ha.project ho hf hcut (hδ.1 β (hclosed i β hi hiβ))
    exact ⟨z,(eq i z).mpr ⟨a,Y,hia,hiY,hz⟩⟩)
  simp only [eq] at hZe
  exact ⟨Z,hZ,hZe⟩

theorem forcingOrder.family_union (ho : forcingOrder P R t)
    {Y N : M} (hN : functionOn N Y) (hn : ∀ i z, graphAt N i z → groundName P z)
    {G : Set M} (hg : GroundGeneric P R G) :
    ∃ U : hg.Extension ho.preorder, ∀ x, belongs x U ↔
      ∃ i, belongs i Y ∧ ∃ z : GroundName P, graphAt N i z.val ∧
        belongs x (hg.interpret ho.preorder z) := by
  let _ := hg.zfc ho
  obtain ⟨a,ha⟩ := ho.name_family hN hn
  obtain ⟨D,hD,_⟩ := (ha G hg).1.range
  obtain ⟨U,hU⟩ := ground_union D
  refine ⟨U,fun x => (hU x).trans ⟨?_,?_⟩⟩
  · rintro ⟨V,hV,hxV⟩
    obtain ⟨i,hi⟩ := (hD V).mp hV
    obtain ⟨j,hj,_,z,hz,he⟩ := (ha G hg).2 i V |>.mp hi
    exact ⟨j,hj,z,hz,he ▸ hxV⟩
  · rintro ⟨i,hi,z,hz,hxz⟩
    exact ⟨hg.interpret ho.preorder z,(hD _).mpr
      ⟨hg.embed ho i,((ha G hg).2 _ _).mpr ⟨i,hi,rfl,z,hz,rfl⟩⟩,hxz⟩

end Michael.Internal
