module

public import Michael.Forcing.GroundFunctionBounds
public import Michael.Forcing.GroundRealCapture

/-! # Uniform localization of names for small ordinal-valued functions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R t p X K κ w B I C T : M}

theorem forcingOrder.forcesFunction.bounded_range {ho : forcingOrder P R t}
    {f : GroundName P} (hf : ho.forcesFunction p f X κ) (hp : belongs p P)
    (hc : groundChainBound P R K) (hκ : groundHartogs K κ)
    (hk : groundIndexSize K) (hX : embeds X K) :
    ∃ b, belongs b κ ∧ ho.forcesFunction p f X b := by
  obtain ⟨W,hW,hWe⟩ := hf.table
  obtain ⟨F,hF,hbound⟩ := hW.bounds ho.preorder hc hκ hk
  obtain ⟨b,hb,hFb⟩ := hκ.bounded hk hX hF
  refine ⟨b,hb,?_⟩
  let v : Fin 3 → GroundName P := ![f,ho.check X,ho.check b]
  have he : Subtype.val ∘ v = ![f.val,(ho.check X).val,(ho.check b).val] := by
    funext j; fin_cases j <;> rfl
  change groundForces P R (functionGraphF (0 : Fin 3) 1 2) p _
  rw [← he]
  apply (groundForces_iff_generics ho.preorder hp _ v).mpr
  intro G hg hpg
  let _ := hg.zfc ho
  apply (realize_functionGraph _ _ _ _ _).mpr
  have hfun := (hg.function_iff ho f X κ).mpr ⟨p,hpg,hf⟩
  apply hfun.restrict_range
  intro x y hxy
  have hx := (show functionOn (hg.interpret ho.preorder f) (hg.embed ho X) from
    ⟨hg.embed ho κ,hfun⟩).domain hxy
  have hy := hfun.value hx hxy
  obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x X).mp hx
  obtain ⟨y,hy0,rfl⟩ := (hg.belongs_embed_iff ho y κ).mp hy
  obtain ⟨q,hq,hvalue⟩ := (hg.value_iff ho f x y).mp hxy
  obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hpg hq
  have hval : ho.decidesValue r f x y :=
    groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
      (v := ![f.val,(ho.check x).val,(ho.check y).val]) hvalue ho.preorder hrq
  obtain ⟨z,_,hxz,_⟩ := hF.2 x hx0
  have hyz := hbound x z hxz r y ⟨hrp,hy0,(hWe r (hg.domain hr) x hx0 y hy0).mpr hval⟩
  exact (hg.embed_mem ho y b).mpr ((hκ.cardinal.1.member hb).1 z (hFb x z hxz) y hyz)

theorem groundIndexSystem.ordinal_function_capture (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : forcingOrder P R t)
    (hc : groundChainBound P R K) (hX : embeds X K) (f : GroundName P)
    (hp : belongs p P) (hfun : ho.forcesFunction p f X κ) :
    ∃ b, belongs b κ ∧ ∃ i, belongs i κ ∧
      ∀ j, belongs j κ → isSubset i j → ∀ Q S c F,
        (hs : groundPrefixStage P R T C w j Q S c F) →
          ∃ z : GroundName Q, ∀ {G : Set M} (hg : GroundGeneric P R G), p ∈ G →
            let hq := hg.project ho.preorder hs.proj
            functionGraph (hq.interpret hs.order.preorder z) (hq.embed hs.order X)
              (hq.embed hs.order b) ∧
            ∀ x, belongs x X → ∀ y, belongs y b →
              (graphAt (hg.interpret ho.preorder f) (hg.embed ho x) (hg.embed ho y) ↔
                graphAt (hq.interpret hs.order.preorder z) (hq.embed hs.order x) (hq.embed hs.order y)) := by
  obtain ⟨b,hb,hfb⟩ := hfun.bounded_range hp hc h.second h.size hX
  obtain ⟨i,hi,he⟩ := h.function_capture ht hh hr ho hc hX (h.second.small b hb) f
  refine ⟨b,hb,i,hi,?_⟩
  intro j hj hij Q S c F hs
  obtain ⟨z,hz⟩ := he j hj hij Q S c F hs
  exact ⟨z,fun hg hpg => hz hg ((hg.function_iff ho f X b).mpr ⟨p,hpg,hfb⟩)⟩

end Michael.Internal
