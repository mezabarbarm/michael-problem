module

public import Michael.Forcing.GroundTube

/-! # Internal countable subcovers of products with compact subspaces -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w X T B P F K Q : M}

theorem ground_tube_subcovers (hw : omegaSet w) (hL : lindelof X T w)
    (hQ : cartesian Q X K)
    (hloc : ∀ x, belongs x X → ∃ V, belongs V T ∧ belongs x V ∧
      ∃ D, isSubset D F ∧ groundFinite D w ∧ groundTubeCover V K D) :
    ∃ D, isSubset D F ∧ embeds D w ∧ covers Q D := by
  let φ : Code 4 := exQ (isSubsetF 4 1 ⊓
    (groundFiniteF 4 0 ⊓ groundTubeCoverF 3 2 4))
  obtain ⟨S,hS⟩ := ground_separate T φ ![w,F,K]
  have hs (V : M) : belongs V S ↔ belongs V T ∧
      ∃ D, isSubset D F ∧ groundFinite D w ∧ groundTubeCover V K D := by
    simp only [hS,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_isSubset,realize_groundFinite,realize_groundTubeCover]
    rfl
  have hSX : covers X S := by
    intro x hx
    obtain ⟨V,hVT,hxV,D,hDF,hDf,htube⟩ := hloc x hx
    exact ⟨V,(hs V).mpr ⟨hVT,D,hDF,hDf,htube⟩,hxV⟩
  obtain ⟨A,hAS,hAc,hAX⟩ := hL S ⟨fun V hV => ((hs V).mp hV).1,hSX⟩
  let ψ : Code 5 := isSubsetF 4 1 ⊓ (groundFiniteF 4 0 ⊓ groundTubeCoverF 3 2 4)
  obtain ⟨H,hH,hH'⟩ := ground_uniformize A ψ ![w,F,K] (by
    intro V hV
    obtain ⟨D,hD⟩ := ((hs V).mp (hAS V hV)).2
    refine ⟨D,?_⟩
    simp only [ψ,BoundedFormula.realize_inf,realize_isSubset,realize_groundFinite,
      realize_groundTubeCover]
    exact hD)
  have hh (V D : M) (hVD : graphAt H V D) :
      isSubset D F ∧ groundFinite D w ∧ groundTubeCover V K D := by
    have h := hH' V D hVD
    simp only [ψ,BoundedFormula.realize_inf,realize_isSubset,realize_groundFinite,
      realize_groundTubeCover] at h
    exact h
  obtain ⟨L,hR,_⟩ := hH.range
  obtain ⟨D,hD⟩ := ground_union L
  have hDc : embeds D w := embeds_indexed_union_omega hw hAc hH
    (fun V _ E hVE => (hh V E hVE).2.1.countable hw) (by
      intro U hU
      obtain ⟨E,hEL,hUE⟩ := (hD U).mp hU
      obtain ⟨V,hVE⟩ := (hR E).mp hEL
      exact ⟨V,hH.domain hVE,E,hVE,hUE⟩)
  refine ⟨D,?_,hDc,?_⟩
  · intro U hU
    obtain ⟨E,hEL,hUE⟩ := (hD U).mp hU
    obtain ⟨V,hVE⟩ := (hR E).mp hEL
    exact (hh V E hVE).1 U hUE
  · intro p hp
    obtain ⟨x,hx,f,hf,hpair⟩ := (hQ p).mp hp
    obtain ⟨V,hVA,hxV⟩ := hAX x hx
    obtain ⟨E,hVE,_⟩ := hH.entry hVA
    obtain ⟨U,hUE,hUxf⟩ := (hh V E hVE).2.2 x hxV f hf
    exact ⟨U,(hD U).mpr ⟨E,(hR E).mpr ⟨V,hVE⟩,hUE⟩,
      (graphAt_iff hpair U).mp hUxf⟩

theorem ground_lindelof_compact_subcovers (hw : omegaSet w) (ht : topology X T)
    (hL : lindelof X T w) (hk : baireCompact K B w) (hKB : isSubset K B)
    (hQ : cartesian Q X K) (hcov : covers Q F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w) :
    ∃ D, isSubset D F ∧ embeds D w ∧ covers Q D := by
  apply ground_tube_subcovers hw hL hQ
  intro x hx
  apply ground_compact_tube hw ht hk hKB hop _ hx
  intro f hf
  obtain ⟨p,hp⟩ := pairCode_exists x f
  obtain ⟨U,hUF,hpU⟩ := hcov p ((hQ p).mpr ⟨x,hx,f,hf,hp⟩)
  exact ⟨U,hUF,p,hpU,hp⟩

end Michael.Internal
