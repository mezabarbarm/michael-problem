module

public import Michael.Forcing.GroundPrefixFamilies
public import Michael.Forcing.GroundPrefixContinuum
public import Michael.Forcing.GroundBitReindex

/-! # The internal set of reals of a proper prefix has size at most omega one -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w B K κ I C T L β Q S b F : M} {G : Set M}

theorem groundLabeled.prefix_real_family (hl : groundLabeled T C K w κ L)
    (h : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ)
    (ho : forcingOrder P R t) (hp : groundProper P R w) (hβ : belongs β κ)
    (hs : groundPrefixStage P R T C w β Q S b F) (hg : GroundGeneric P R G)
    {A : hg.Extension ho.preorder} (hA : baireSpace A (hg.embed ho w)) :
    ∃ E : hg.Extension ho.preorder, isSubset E A ∧ embeds E (hg.embed ho K) ∧
      ∀ f, belongs f E ↔ ∃ z : (hg.project ho.preorder hs.proj).Extension hs.order.preorder,
        GroundRealTrace hg ho (hg.project ho.preorder hs.proj) hs.order w f z := by
  let _ := hg.zfc ho
  obtain ⟨D,hD,hDw⟩ := h.omega.indexSize.2
  obtain ⟨Y,hY,hYK⟩ := hl.prefix_cover h ht hh hr ho.preorder hp hβ hs
  obtain ⟨Z,hZ,hZK⟩ := hY.reindex hs.order.preorder hDw hYK
  obtain ⟨E,hEA,hEZ,he⟩ := hs.proj.real_family ho hs.order hg hD hZ hA
  exact ⟨E,hEA,hEZ.trans (hg.embed_embeds ho hZK),he⟩

end Michael.Internal
