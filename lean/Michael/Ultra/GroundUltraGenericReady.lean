module

public import Michael.Ultra.GroundUltraGenericUniform
public import Michael.Model.GroundMichaelAssemblyUltra

/-! # The remaining pure-reading input for the second component

The premise asks for finite ground selectors along a single tree for
each narrow family in the generic extension. Neither the block layout,
nor domination, nor the common old witness is an input.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

namespace GroundGeneric
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem ultra_ready_of_selection
    (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    (hsel : groundUltraSelectors Ω w U)
    (hread : ∀ z E H, hg.ultraBranch ho w Ω L U z →
      groundUltraChain (hg.embed ho w) z E H → hg.ultraSelection ho w Ω z E) :
    hg.ultraReady ho w := by
  obtain ⟨z,hz⟩ := hg.ultra_branch ho hw h
  obtain ⟨E,H,hc⟩ := hz.chain h
  obtain ⟨C,F,htab⟩ := h.2.2.2.2.2.2.2.tables hw h.1
  obtain ⟨V,hV⟩ := hz.evaluate hw h htab.prev
  obtain ⟨W,hW⟩ := hz.evaluate hw h htab.left
  obtain ⟨B,hB⟩ := hz.layout hw h hc htab hV hW
  exact ⟨B,E,W,H,V,hB,hV.fn,hz.requests hw h hc,
    hz.uniform hw h hsel hc htab hV hW (hread z E H hz hc)⟩

end GroundGeneric
end Michael.Internal
