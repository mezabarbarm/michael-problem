module

public import Michael.Model.GroundTailFactorCuts
public import Michael.Forcing.GroundRealTrace

/-!
# A frozen sequence of full tail conditions

The order, the set of cuts, and the sequence in this module need only
exist inside the extension. On overlaps, coordinates at or above γ must
agree literally; conditions below γ are allowed to change. Descent is
required only for the separative preorder.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Q Z J F γ δ C w : M}

/-- All clauses are interpreted in the same model, typically M[Gγ]. -/
structure GroundTailFusion (Q Z w γ δ J F : M) : Prop where
  small : embeds J w
  cuts : isSubset J δ
  base : ∀ i, belongs i J → isSubset γ i
  cofinal : unionSet δ J
  sequence : functionGraph F J Q
  descent : ∀ i k u v, graphAt F i u → graphAt F k v → belongs i k →
    ∀ z, graphAt Z z v → groundCompatible Z z u
  fixed : ∀ i k u v, graphAt F i u → graphAt F k v → belongs i k →
    ∀ j x y, belongs j i → ¬belongs j γ → graphAt u j x → graphAt v j y → x = y

/-- Build a new internal history from the frozen coordinates, without
turning the family into a sequence in the old ground model. -/
theorem GroundTailFusion.history (h : GroundTailFusion Q Z w γ δ J F)
    (hw : omegaSet w) (hδ : ordinalSet δ)
    (hist : ∀ u, belongs u Q → groundHistory u δ C w) :
    ∃ f, groundHistory f δ C w ∧
      ∀ i u, graphAt F i u → ∀ j x, belongs j i → ¬belongs j γ → graphAt u j x →
        graphAt f j x := by
  have hF : functionOn F J := ⟨Q,h.sequence⟩
  have hh {i u} (hu : graphAt F i u) := hist u (h.sequence.value (hF.domain hu) hu)
  obtain ⟨A,hA,hA'⟩ := ground_uniformize J
    (exQ (graphAtF 0 1 3 ⊓ groundRestrictionF 2 3 1)) ![F] (by
      intro i hi
      obtain ⟨u,hu,_⟩ := hF.entry hi
      obtain ⟨a,ha,_⟩ := (hh hu).1.1.restrict (hδ.1 _ (h.cuts _ hi))
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_groundRestriction]
      exact ⟨a,u,hu,ha⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_groundRestriction] at hA'
  change ∀ i a, graphAt A i a → ∃ u, graphAt F i u ∧ groundRestriction a u i at hA'
  have short (i a) (ha : graphAt A i a) : groundHistory a i C w := by
    obtain ⟨u,hu,hr⟩ := hA' i a ha
    exact hr.history (hh hu)
  let φ : Code 3 := exQ (exQ (graphAtF 0 3 4 ⊓ graphAtF 4 1 2))
  obtain ⟨f,hf,he⟩ := ground_uniformize δ φ ![A] (by
    intro j hj
    obtain ⟨i,hi,hji⟩ := (h.cofinal j).mp hj
    obtain ⟨a,ha,_⟩ := hA.entry hi
    obtain ⟨x,hx,_⟩ := (short i a ha).1.1.entry hji
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
    exact ⟨x,i,a,ha,hx⟩)
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at he
  change ∀ j x, graphAt f j x → ∃ i a, graphAt A i a ∧ graphAt a j x at he
  have hhist : groundHistory f δ C w := by
    refine ⟨⟨hf,?_⟩,groundSmallSupport.of_cover hw h.small hA short ?_⟩
    · intro j x hx
      obtain ⟨i,a,ha,hx⟩ := he j x hx
      exact (short i a ha).1.2 _ _ hx
    · rintro j _ ⟨x,hx,hn⟩
      obtain ⟨i,a,ha,hx⟩ := he j x hx
      exact ⟨i,a,ha,x,hx,hn⟩
  refine ⟨f,hhist,?_⟩
  intro i u hu j x hji hj hx
  obtain ⟨y,hy,_⟩ := hf.entry ((hh hu).1.1.domain hx)
  obtain ⟨k,a,ha,hay⟩ := he j y hy
  obtain ⟨v,hv,hav⟩ := hA' k a ha
  have hjk := hav.1.domain hay
  have hyv := hay.mono hav.2
  have ei : x = y := by
    rcases ground_ordinal_compare (hδ.member (h.cuts _ (hF.domain hu)))
        (hδ.member (h.cuts _ (hF.domain hv))) with hik|rfl|hki
    · exact h.fixed _ _ _ _ hu hv hik _ _ _ hji hj hx hyv
    · obtain rfl := hF.single hu hv
      exact (hh hu).1.1.single hx hyv
    · exact (h.fixed _ _ _ _ hv hu hki _ _ _ hjk hj hyv hx).symm
  exact ei.symm ▸ hy

/-- One later cut above two prescribed indices. -/
theorem GroundTailFusion.later (h : GroundTailFusion Q Z w γ δ J F)
    (hδ : ordinalSet δ) {i j : M} (hi : belongs i δ) (hj : belongs j δ) :
    ∃ k, belongs k J ∧ belongs i k ∧ belongs j k := by
  rcases ground_ordinal_compare (hδ.member hi) (hδ.member hj) with hij|rfl|hji
  · obtain ⟨k,hk,hjk⟩ := (h.cofinal j).mp hj
    exact ⟨k,hk,(hδ.member (h.cuts _ hk)).1 _ hjk _ hij,hjk⟩
  · obtain ⟨k,hk,hik⟩ := (h.cofinal i).mp hi
    exact ⟨k,hk,hik,hik⟩
  · obtain ⟨k,hk,hik⟩ := (h.cofinal i).mp hi
    exact ⟨k,hk,hik,(hδ.member (h.cuts _ hk)).1 _ hik _ hji⟩

omit [M ⊨ ZFC.theory] in
/-- Projections preserve the separative comparison. -/
theorem GroundProjection.project_separative {S L ρ x y a b : M}
    (h : GroundProjection ρ S L Q Z) (hl : preorderOn S L)
    (hx : graphAt ρ x a) (hy : graphAt ρ y b)
    (he : ∀ z, graphAt L z x → groundCompatible L z y) :
    ∀ u, graphAt Z u a → groundCompatible Z u b := by
  intro u hu
  obtain ⟨r,hrx,hru⟩ := h.lift hx hu
  obtain ⟨s,hsr,hsy⟩ := he r hrx
  obtain ⟨v,_,hsv,_⟩ := h.graph.2 _ (hl.2.1 _ _ hsr).1
  exact ⟨v,h.mono hsv hru hsr,h.mono hsv hy hsy⟩

end Michael.Internal
