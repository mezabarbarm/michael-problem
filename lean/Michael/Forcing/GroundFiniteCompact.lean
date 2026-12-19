module

public import Michael.Forcing.GroundIndexedCovers

/-! # Internally finite subspaces are compact -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {K B w : M}

theorem groundFinite.compact (hk : groundFinite K w) : baireCompact K B w := by
  intro F _ hc
  obtain ⟨G,hG,hG'⟩ := ground_uniformize K (belongsF 2 0 ⊓ belongsF 1 2) ![F] (by
    intro x hx
    obtain ⟨U,hUF,hxU⟩ := hc x hx
    refine ⟨U,?_⟩
    simp only [BoundedFormula.realize_inf,realize_belongs]
    exact ⟨hUF,hxU⟩)
  have hg (x U : M) (hxU : graphAt G x U) : belongs U F ∧ belongs x U := by
    have h := hG' x U hxU
    simp only [BoundedFormula.realize_inf,realize_belongs] at h
    exact h
  obtain ⟨E,hE,_⟩ := hG.range
  refine ⟨E,?_,hk.image (hG.onto hE),?_⟩
  · intro U hU
    obtain ⟨x,hxU⟩ := (hE U).mp hU
    exact (hg x U hxU).1
  · intro x hx
    obtain ⟨U,hxU,_⟩ := hG.entry hx
    exact ⟨U,(hE U).mpr ⟨x,hxU⟩,(hg x U hxU).2⟩

end Michael.Internal
