module

public import Michael.Forcing.GroundDiagramSize
public import Michael.Forcing.GroundClosure

/-! # Bounds for supports of internal countable families of histories -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P C w δ U : M}

theorem groundHistories.countable_support_cut (hh : groundHistories P δ C w)
    (hw : omegaSet w) (hc : groundCountableBounds w δ)
    (hU : isSubset U P) (hu : embeds U w) :
    ∃ β, belongs β δ ∧ ∀ p, belongs p U → ∀ i, groundActive p i → belongs i β := by
  obtain ⟨Y,F,hF,he⟩ := ground_function U (groundSupportF 2 1 0) ![δ] (by
    intro p _
    simp only [realize_groundSupport]
    exact ground_support p δ)
  simp only [realize_groundSupport] at he
  obtain ⟨S,hS⟩ := ground_union Y
  have hs : embeds S w := by
    apply embeds_indexed_union_omega hw hu (show functionOn F U from ⟨Y,hF.1⟩)
    · intro p hp A hpa
      obtain ⟨A',hA',ha'⟩ := ((hh p).mp (hU p hp)).2
      exact (show A' = A from (ground_support p δ).unique hA' ((he p hp A).mp hpa)) ▸ ha'
    · intro i hi
      obtain ⟨A,hA,hiA⟩ := (hS i).mp hi
      obtain ⟨p,hp,hpa⟩ := hF.2 A hA
      exact ⟨p,hp,A,hpa,hiA⟩
  have hsδ : isSubset S δ := by
    intro i hi
    obtain ⟨A,hA,hiA⟩ := (hS i).mp hi
    obtain ⟨p,hp,hpa⟩ := hF.2 A hA
    exact (((he p hp A).mp hpa) i).mp hiA |>.1
  obtain ⟨β,hβ,hb⟩ := hc S hsδ hs
  refine ⟨β,hβ,?_⟩
  intro p hp i hi
  obtain ⟨A,hA,hpa,_⟩ := hF.1.2 p hp
  obtain ⟨x,hx,hne⟩ := hi
  exact hb i ((hS i).mpr ⟨A,hA,(((he p hp A).mp hpa) i).mpr
    ⟨((hh p).mp (hU p hp)).1.1.domain hx,x,hx,hne⟩⟩)

end Michael.Internal
