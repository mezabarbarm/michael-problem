module

public import Michael.Forcing.GroundFunctionDecisions
public import Michael.Forcing.GroundCofinalityPreservation

/-! # Old pointwise bounds for new ordinal functions

The chain bound controls all possible values of each row. Internal choice
forms a single ground function of bounds on the entire prescribed domain.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t p A W K κ w x : M} {G : Set M}

theorem groundDecisionRow.bounded (h : groundDecisionRow R p κ W x)
    (ho : preorderOn P R) (hc : groundChainBound P R K)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K) :
    ∃ b, belongs b κ ∧ ∀ q y, groundDecision R p κ W x q y → belongs y b := by
  obtain ⟨D,hD,_⟩ := ground_possibilities R p κ W x
  have hDκ : isSubset D κ := by
    intro y hy
    obtain ⟨_,hy'⟩ := (hD y).mp hy
    exact hy'.2.1
  obtain ⟨f,hf,he⟩ := ground_definable_function D κ (sameF 0 1)
    (default : Fin 0 → M) Eq (fun _ _ => realize_same _ _ _ _)
    (fun y _ => ⟨y,rfl,fun _ h => h.symm⟩) (fun y hy z e => e ▸ hDκ y hy)
  obtain ⟨b,hb,hbound⟩ := hκ.bounded hk (h.small ho hc hD) hf
  exact ⟨b,hb,fun q y hy => hbound y y ((he y ((hD y).mpr ⟨q,hy⟩) y).mpr rfl)⟩

theorem groundDecisionTable.bounds (h : groundDecisionTable R p A κ W)
    (ho : preorderOn P R) (hc : groundChainBound P R K)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K) :
    ∃ F, functionGraph F A κ ∧ ∀ x z, graphAt F x z →
      ∀ q y, groundDecision R p κ W x q y → belongs y z := by
  let φ : Code 6 := belongsF 5 2 ⊓ allQ (allQ
    (impQ (groundDecisionF 0 1 2 3 4 6 7) (belongsF 7 5)))
  have eq (x z : M) : φ.Realize default (Fin.snoc (Fin.snoc ![R,p,κ,W] x) z) ↔
      belongs z κ ∧ ∀ q y, groundDecision R p κ W x q y → belongs y z := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,realize_groundDecision,realize_belongs]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize A φ ![R,p,κ,W] (by
    intro x hx
    simp only [eq]
    exact (h x hx).bounded ho hc hκ hk)
  simp only [eq] at he
  obtain ⟨B,hf⟩ := hF
  exact ⟨F,hf.restrict_range (fun x z hxz => (he x z hxz).1),
    fun x z hxz => (he x z hxz).2⟩

variable [Countable M]

theorem GroundGeneric.function_majorant (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hc : groundChainBound P R K)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    {f : hg.Extension ho.preorder} (hf : functionGraph f (hg.embed ho A) (hg.embed ho κ)) :
    ∃ F : M, functionGraph F A κ ∧ ∀ x z, graphAt F x z →
      ∀ y, graphAt f (hg.embed ho x) y → belongs y (hg.embed ho z) := by
  obtain ⟨a,rfl⟩ := hg.interpret_surjective ho.preorder f
  obtain ⟨p,hp,hpF⟩ := (hg.function_iff ho a A κ).mp hf
  obtain ⟨W,hW,hWe⟩ := hpF.table
  obtain ⟨F,hF,hbound⟩ := hW.bounds ho.preorder hc hκ hk
  refine ⟨F,hF,?_⟩
  intro x z hxz y hxy
  have hx := (show functionOn F A from ⟨κ,hF⟩).domain hxz
  obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff ho y κ).mp
    (hf.value ((hg.embed_mem ho x A).mpr hx) hxy)
  obtain ⟨q,hq,hval⟩ := (hg.value_iff ho a x y).mp hxy
  obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hp hq
  have hrval : ho.decidesValue r a x y :=
    groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
      (v := ![a.val,(ho.check x).val,(ho.check y).val]) hval ho.preorder hrq
  exact (hg.embed_mem ho y z).mpr
    (hbound x z hxz r y ⟨hrp,hy,(hWe r (hg.domain hr) x hx y hy).mpr hrval⟩)

theorem GroundGeneric.closed_function_cut (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hK : groundHartogs w K)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hc : groundChainBound P R K) (hm : groundMasterSupply P R w)
    {f : hg.Extension ho.preorder} (hf : functionGraph f (hg.embed ho κ) (hg.embed ho κ)) :
    ∃ δ : M, belongs δ κ ∧ groundCountableBounds w δ ∧
      groundCountableBounds (hg.embed ho w) (hg.embed ho δ) ∧
      ∀ x y, belongs x (hg.embed ho δ) → graphAt f x y → belongs y (hg.embed ho δ) := by
  let _ := hg.zfc ho
  obtain ⟨F,hF,hbound⟩ := hg.function_majorant ho hc hκ hk hf
  obtain ⟨δ,hδ,hδc,hclosed⟩ := hκ.closed_point hk hK hw hF
  refine ⟨δ,hδ,hδc,hg.embed_countableBounds ho hw hm hδc,?_⟩
  intro x y hx hxy
  obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x δ).mp hx
  obtain ⟨z,_,hxz,_⟩ := hF.2 x (hκ.cardinal.1.1 δ hδ x hx0)
  have hzδ := (hg.embed_mem ho z δ).mpr (hclosed x z hx0 hxz)
  exact ((hg.embed_ordinal ho δ).mpr (hκ.cardinal.1.member hδ)).1
    (hg.embed ho z) hzδ y (hbound x z hxz y hxy)

end Michael.Internal
