module

public import Michael.Forcing.GroundFunctionBounds

/-! # Closed cuts above a prescribed ordinal -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w K κ α β F : M}

theorem groundHartogs.pair_bound (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hα : belongs α κ) (hβ : belongs β κ) :
    ∃ b, belongs b κ ∧ belongs α b ∧ belongs β b := by
  rcases ground_ordinal_compare (hκ.cardinal.1.member hα)
      (hκ.cardinal.1.member hβ) with h | h | h
  · obtain ⟨b,hb⟩ := ground_successor β
    exact ⟨b,hκ.limit hk hβ hb,(hb α).mpr (.inl h),(hb β).mpr (.inr rfl)⟩
  · subst α
    obtain ⟨b,hb⟩ := ground_successor β
    exact ⟨b,hκ.limit hk hβ hb,(hb β).mpr (.inr rfl),(hb β).mpr (.inr rfl)⟩
  · obtain ⟨b,hb⟩ := ground_successor α
    exact ⟨b,hκ.limit hk hα hb,(hb α).mpr (.inr rfl),(hb β).mpr (.inl h)⟩

theorem groundHartogs.closed_point_above (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hK : groundHartogs w K) (hw : omegaSet w) (hα : belongs α κ)
    (hF : functionGraph F κ κ) :
    ∃ δ, belongs δ κ ∧ belongs α δ ∧ groundCountableBounds w δ ∧
      ∀ i y, belongs i δ → graphAt F i y → belongs y δ := by
  let φ : Code 5 := belongsF 4 0 ⊓ (belongsF 2 4 ⊓
    allQ (impQ (graphAtF 1 3 5) (belongsF 5 4)))
  have eq (i y : M) : φ.Realize default (Fin.snoc (Fin.snoc ![κ,F,α] i) y) ↔
      belongs y κ ∧ belongs α y ∧ ∀ z, graphAt F i z → belongs z y := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,realize_belongs,realize_graphAt]
    rfl
  obtain ⟨G,hG,he⟩ := ground_uniformize κ φ ![κ,F,α] (by
    intro i hi
    obtain ⟨z,hz,hiz,_⟩ := hF.2 i hi
    obtain ⟨y,hy,hay,hzy⟩ := hκ.pair_bound hk hα hz
    refine ⟨y,(eq i y).mpr ⟨hy,hay,?_⟩⟩
    intro u hiu
    exact (hF.single hi hiz hiu) ▸ hzy)
  simp only [eq] at he
  obtain ⟨B,hG⟩ := hG
  have hGκ := hG.restrict_range (fun i y hiy => (he i y hiy).1)
  obtain ⟨δ,hδ,hc,hcl⟩ := hκ.closed_point hk hK hw hGκ
  obtain ⟨e,_,hempty⟩ := hw.1.1
  obtain ⟨i,hi,_⟩ := hc e (fun x hx => (hempty x hx).elim)
    ((groundFinite.empty hw hempty).countable hw)
  obtain ⟨y,_,hiy,_⟩ := hGκ.2 i (hκ.cardinal.1.1 δ hδ i hi)
  have hδo := hκ.cardinal.1.member hδ
  refine ⟨δ,hδ,hδo.1 y (hcl i y hi hiy) α (he i y hiy).2.1,hc,?_⟩
  intro i z hi hiz
  obtain ⟨y,_,hiy,_⟩ := hGκ.2 i (hκ.cardinal.1.1 δ hδ i hi)
  exact hδo.1 y (hcl i y hi hiy) z ((he i y hiy).2.2 z hiz)

variable {P R t : M} {G : Set M} [Countable M]

theorem GroundGeneric.closed_function_cut_above (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hK : groundHartogs w K)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K) (hα : belongs α κ)
    (hc : groundChainBound P R K) (hm : groundMasterSupply P R w)
    {f : hg.Extension ho.preorder} (hf : functionGraph f (hg.embed ho κ) (hg.embed ho κ)) :
    ∃ δ : M, belongs δ κ ∧ belongs α δ ∧ groundCountableBounds w δ ∧
      groundCountableBounds (hg.embed ho w) (hg.embed ho δ) ∧
      ∀ x y, belongs x (hg.embed ho δ) → graphAt f x y → belongs y (hg.embed ho δ) := by
  let _ := hg.zfc ho
  obtain ⟨F,hF,hbound⟩ := hg.function_majorant ho hc hκ hk hf
  obtain ⟨δ,hδ,hαδ,hδc,hclosed⟩ := hκ.closed_point_above hk hK hw hα hF
  refine ⟨δ,hδ,hαδ,hδc,hg.embed_countableBounds ho hw hm hδc,?_⟩
  intro x y hx hxy
  obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x δ).mp hx
  obtain ⟨z,_,hxz,_⟩ := hF.2 x (hκ.cardinal.1.1 δ hδ x hx0)
  have hzδ := (hg.embed_mem ho z δ).mpr (hclosed x z hx0 hxz)
  exact ((hg.embed_ordinal ho δ).mpr (hκ.cardinal.1.member hδ)).1
    (hg.embed ho z) hzδ y (hbound x z hxz y hxy)

end Michael.Internal
