module

public import Michael.Forcing.GroundCompactSubcovers

/-! # Countable unions of compact pieces inside an arbitrary ground structure -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w X T B P F D Q I H : M}

theorem ground_countable_tube_subcovers (hw : omegaSet w) (hi : embeds I w)
    (hH : functionOn H I) (hQ : cartesian Q X D)
    (hD : ∀ f, belongs f D → ∃ i, belongs i I ∧
      ∃ K, graphAt H i K ∧ belongs f K)
    (hloc : ∀ i, belongs i I → ∀ K, graphAt H i K →
      ∃ E, isSubset E F ∧ embeds E w ∧ groundTubeCover X K E) :
    ∃ E, isSubset E F ∧ embeds E w ∧ covers Q E := by
  let φ : Code 6 := exQ (graphAtF 0 4 6 ⊓ (isSubsetF 5 1 ⊓
    (embedsF 5 2 ⊓ groundTubeCoverF 3 6 5)))
  obtain ⟨G,hG,hG'⟩ := ground_uniformize I φ ![H,F,w,X] (by
    intro i hi
    obtain ⟨K,hiK,_⟩ := hH.entry hi
    obtain ⟨E,hEF,hEc,ht⟩ := hloc i hi K hiK
    refine ⟨E,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_isSubset,realize_embeds,realize_groundTubeCover]
    exact ⟨K,hiK,hEF,hEc,ht⟩)
  have hg (i E : M) (hiE : graphAt G i E) :
      ∃ K, graphAt H i K ∧ isSubset E F ∧ embeds E w ∧ groundTubeCover X K E := by
    have h := hG' i E hiE
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_isSubset,realize_embeds,realize_groundTubeCover] at h
    exact h
  obtain ⟨L,hL,_⟩ := hG.range
  obtain ⟨E,hE⟩ := ground_union L
  have hEc : embeds E w := embeds_indexed_union_omega hw hi hG
    (fun i _ A hiA => by obtain ⟨_,_,_,hc,_⟩ := hg i A hiA; exact hc) (by
      intro U hU
      obtain ⟨A,hAL,hUA⟩ := (hE U).mp hU
      obtain ⟨i,hiA⟩ := (hL A).mp hAL
      exact ⟨i,hG.domain hiA,A,hiA,hUA⟩)
  refine ⟨E,?_,hEc,?_⟩
  · intro U hU
    obtain ⟨A,hAL,hUA⟩ := (hE U).mp hU
    obtain ⟨i,hiA⟩ := (hL A).mp hAL
    obtain ⟨_,_,hAF,_,_⟩ := hg i A hiA
    exact hAF U hUA
  · intro p hp
    obtain ⟨x,hx,f,hf,hpair⟩ := (hQ p).mp hp
    obtain ⟨i,hiI,K,hiK,hfK⟩ := hD f hf
    obtain ⟨A,hiA,_⟩ := hG.entry hiI
    obtain ⟨K',hiK',_,_,ht⟩ := hg i A hiA
    obtain rfl := hH.single hiK' hiK
    obtain ⟨U,hUA,hUxf⟩ := ht x hx f hfK
    exact ⟨U,(hE U).mpr ⟨A,(hL A).mpr ⟨i,hiA⟩,hUA⟩,
      (graphAt_iff hpair U).mp hUxf⟩

theorem ground_sigma_compact_subcovers (hw : omegaSet w) (ht : topology X T)
    (hX : lindelof X T w) (hi : embeds I w) (hH : functionOn H I)
    (hpieces : ∀ i, belongs i I → ∀ K, graphAt H i K →
      isSubset K D ∧ isSubset K B ∧ baireCompact K B w)
    (hD : ∀ f, belongs f D → ∃ i, belongs i I ∧
      ∃ K, graphAt H i K ∧ belongs f K)
    (hQ : cartesian Q X D) (hcov : covers Q F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w) :
    ∃ E, isSubset E F ∧ embeds E w ∧ covers Q E := by
  apply ground_countable_tube_subcovers hw hi hH hQ hD
  intro i hiI K hiK
  obtain ⟨hKD,hKB,hk⟩ := hpieces i hiI K hiK
  obtain ⟨R,hR,_⟩ := ground_product X K
  have hc : covers R F := by
    intro p hp
    obtain ⟨x,hx,f,hf,hpair⟩ := (hR p).mp hp
    exact hcov p ((hQ p).mpr ⟨x,hx,f,hKD f hf,hpair⟩)
  obtain ⟨E,hEF,hEc,hcover⟩ := ground_lindelof_compact_subcovers hw ht hX hk hKB hR hc hop
  refine ⟨E,hEF,hEc,fun x hx f hf => ?_⟩
  obtain ⟨p,hp⟩ := pairCode_exists x f
  obtain ⟨U,hUE,hpU⟩ := hcover p ((hR p).mpr ⟨x,hx,f,hf,hp⟩)
  exact ⟨U,hUE,p,hpU,hp⟩

end Michael.Internal
