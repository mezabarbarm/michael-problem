module

public import Michael.Forcing.GroundCompactCoordinates

/-! # Increasing covers indexed by the ground model's natural numbers -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {K B w H L : M}

theorem baireCompact.increasing_cover (hk : baireCompact K B w) (hw : omegaSet w)
    (hH : functionOn H w) (hL : groundRange H L)
    (hop : ∀ i, belongs i w → ∀ D, graphAt H i D → baireOpen D B w)
    (hmono : ∀ i j, belongs i w → belongs j w → belongs i j →
      ∀ D E, graphAt H i D → graphAt H j E → isSubset D E)
    (hcover : covers K L) : ∃ i, belongs i w ∧ ∃ D, graphAt H i D ∧ isSubset K D := by
  have hopen (D : M) (hD : belongs D L) : baireOpen D B w := by
    obtain ⟨i,hiD⟩ := (hL D).mp hD
    exact hop i (hH.domain hiD) D hiD
  obtain ⟨E,hEL,hEf,hKE⟩ := hk L hopen hcover
  obtain ⟨G,hG,hG'⟩ := ground_uniformize E (belongsF 3 0 ⊓ graphAtF 1 3 2)
    ![w,H] (by
      intro D hD
      obtain ⟨i,hiD⟩ := (hL D).mp (hEL D hD)
      refine ⟨i,?_⟩
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
      exact ⟨hH.domain hiD,hiD⟩)
  have hg (D i : M) (hDi : graphAt G D i) : belongs i w ∧ graphAt H i D := by
    have h := hG' D i hDi
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_graphAt] at h
    exact h
  obtain ⟨Y,hGY⟩ := hG
  have hGw : functionGraph G E w := hGY.restrict_range (fun D i hDi => (hg D i hDi).1)
  obtain ⟨i,hi,hbound⟩ := (show groundFinite E w from hEf).values_bounded hw hGw
  obtain ⟨D,hiD,_⟩ := hH.entry hi
  refine ⟨i,hi,D,hiD,fun g hgK => ?_⟩
  obtain ⟨V,hVE,hgV⟩ := hKE g hgK
  obtain ⟨j,_,hVj,_⟩ := hGw.2 V hVE
  obtain ⟨hj,hjV⟩ := hg V j hVj
  exact hmono j i hj hi (hbound V j hVE hVj) V D hjV hiD g hgV

theorem baireCompact.nested_nonempty (hk : baireCompact K B w) (hw : omegaSet w)
    (hH : functionOn H w)
    (hop : ∀ i, belongs i w → ∀ D, graphAt H i D → baireOpen D B w)
    (hmono : ∀ i j, belongs i w → belongs j w → belongs i j →
      ∀ D E, graphAt H i D → graphAt H j E → isSubset D E)
    (hmiss : ∀ i, belongs i w → ∀ D, graphAt H i D → ∃ g, belongs g K ∧ ¬belongs g D) :
    ∃ g, belongs g K ∧ ∀ i D, graphAt H i D → ¬belongs g D := by
  obtain ⟨L,hL,_⟩ := hH.range
  by_contra hn
  have hcover : covers K L := by
    intro g hg
    by_contra hng
    apply hn
    refine ⟨g,hg,fun i D hiD hgD => ?_⟩
    exact hng ⟨D,(hL D).mpr ⟨i,hiD⟩,hgD⟩
  obtain ⟨i,hi,D,hiD,hKD⟩ := hk.increasing_cover hw hH hL hop hmono hcover
  obtain ⟨g,hg,hng⟩ := hmiss i hi D hiD
  exact hng (hKD g hg)

end Michael.Internal
