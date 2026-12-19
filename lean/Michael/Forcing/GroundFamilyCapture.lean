module

public import Michael.Forcing.GroundRealCapture
public import Michael.Forcing.GroundCurriedFunctions

/-!
# Simultaneous capture of a small family of reals

A family with an internal injection into the first uncountable cardinal
is represented by one function on its product with the internal omega.
One proper prefix therefore contains all its reals, with equality tested
at every internal natural number.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w B K κ I C T : M}

theorem groundIndexSystem.family_capture (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : forcingOrder P R t)
    (hc : groundChainBound P R K) {G : Set M} (hg : GroundGeneric P R G)
    {A : hg.Extension ho.preorder} (ha : embeds A (hg.embed ho K))
    (hf : ∀ f, belongs f A → functionGraph f (hg.embed ho w) (hg.embed ho w)) :
    ∃ i, belongs i κ ∧ ∀ j, belongs j κ → isSubset i j →
      ∀ Q S b F, (hs : groundPrefixStage P R T C w j Q S b F) →
        let hq := hg.project ho.preorder hs.proj
        ∀ f, belongs f A → ∃ z : hq.Extension hs.order.preorder,
          functionGraph z (hq.embed hs.order w) (hq.embed hs.order w) ∧
          ∀ x, belongs x w → ∀ y, belongs y w →
            (graphAt f (hg.embed ho x) (hg.embed ho y) ↔
              graphAt z (hq.embed hs.order x) (hq.embed hs.order y)) := by
  let _ := hg.zfc ho
  classical
  by_cases hne : ∃ f, belongs f A
  · obtain ⟨E,hE⟩ := ha.enumeration hne
    obtain ⟨D,hD,_⟩ := ground_product K w
    have hwK : embeds w K := embeds.subset
      (h.first.cardinal.1.1 _ (h.first.above h.omega.ordinal))
    obtain ⟨W,hW,hWK⟩ := h.size.2
    have hDK : embeds D K := (hD.embeds hW (embeds.refl K) hwK).trans hWK
    obtain ⟨U,hU,heU⟩ := hE.1.uncurry (hg.embed_product ho hD) hf
    obtain ⟨a,rfl⟩ := hg.interpret_surjective ho.preorder U
    obtain ⟨i,hi,he⟩ := h.function_capture ht hh hr ho hc hDK hwK a
    refine ⟨i,hi,?_⟩
    intro j hj hij Q S b F hs
    dsimp only
    let hq := hg.project ho.preorder hs.proj
    let _ := hq.zfc hs.order
    obtain ⟨v,hv⟩ := he j hj hij Q S b F hs
    obtain ⟨hvf,hve⟩ := hv hg hU
    intro f hfa
    obtain ⟨x,hx,hxf⟩ := hE.2 f hfa
    obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x K).mp hx
    obtain ⟨z,hz,hze⟩ := hvf.row (hq.embed_product hs.order hD)
      ((hq.embed_mem hs.order x K).mpr hx0)
    refine ⟨z,hz,?_⟩
    intro k hk l hl
    obtain ⟨p,hp⟩ := pairCode_exists x k
    have hpD : belongs p D := (hD p).mpr ⟨x,hx0,k,hk,hp⟩
    have hu : graphAt (hg.interpret ho.preorder a) (hg.embed ho p) (hg.embed ho l) ↔
        graphAt f (hg.embed ho k) (hg.embed ho l) := by
      rw [heU (hg.embed ho x) ((hg.embed_mem ho x K).mpr hx0)
        (hg.embed ho k) ((hg.embed_mem ho k w).mpr hk)
        (hg.embed ho p) ((hg.embed_pair ho p x k).mpr hp)]
      constructor
      · rintro ⟨f',hxf',hkf'⟩
        obtain rfl := hE.1.single ((hg.embed_mem ho x K).mpr hx0) hxf' hxf
        exact hkf'
      · intro hkf
        exact ⟨f,hxf,hkf⟩
    have hr : graphAt z (hq.embed hs.order k) (hq.embed hs.order l) ↔
        graphAt (hq.interpret hs.order.preorder v) (hq.embed hs.order p) (hq.embed hs.order l) := by
      rw [hze (hq.embed hs.order k) ((hq.embed_mem hs.order k w).mpr hk)]
      constructor
      · rintro ⟨p',hp',he⟩
        obtain rfl := hp'.unique ((hq.embed_pair hs.order p x k).mpr hp)
        exact he
      · intro he
        exact ⟨_,(hq.embed_pair hs.order p x k).mpr hp,he⟩
    exact hu.symm.trans ((hve p hpD l hl).trans hr.symm)
  · refine ⟨K,h.second.above h.first.cardinal.1,?_⟩
    intro j hj hij Q S b F hs
    dsimp only
    intro f hfa
    exact (hne ⟨f,hfa⟩).elim

end Michael.Internal
