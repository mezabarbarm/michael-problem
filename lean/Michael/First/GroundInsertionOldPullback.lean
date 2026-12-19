module

public import Michael.First.GroundInsertionListsBounded

/-! # Pulling an output slalom back to binary words

For this specific coding the parity bit of digit j determines bit j.
There is no need to change lengths: even over a nonstandard model, at
level i one obtains an injection from the surviving input words into
the given list of output words. This is not asserted for an arbitrary
homeomorphism of Cantor space onto a compact set.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w A B d X L a y S F g Y i D V : M}

namespace groundOutputMap

/-- Pair each surviving input with a listed output prefix of the same
length. If two inputs choose the same output, parity identifies them. -/
theorem listed_inputs_embed (h : groundOutputMap w A B d X L a y S F)
    (hD : graphAt Y i D) (hon : functionOn Y w)
    (hV : ∀ u, belongs u V → functionGraph u i B ∧
      ∃ b f, isSubset u b ∧ graphAt F b f ∧ groundListAdmits w Y f i) :
    embeds V D := by
  let φ : Code 6 := belongsF 5 0 ⊓ (functionGraphF 5 1 2 ⊓
    exQ (exQ (isSubsetF 4 6 ⊓ (graphAtF 3 6 7 ⊓ isSubsetF 5 7))))
  obtain ⟨p,hp,he⟩ := ground_uniformize V φ ![D,i,w,F] (by
    intro u hu
    obtain ⟨_,b,f,hub,hbf,E,t,hE,ht,htf,hts⟩ := hV u hu
    obtain rfl := hon.single hD hE
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_functionGraph,realize_isSubset,realize_graphAt]
    exact ⟨t,ht,htf,b,f,hub,hbf,hts⟩)
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_functionGraph,realize_isSubset,realize_graphAt] at he
  change ∀ u t, graphAt p u t → belongs t D ∧ functionGraph t i w ∧
    ∃ b f, isSubset u b ∧ graphAt F b f ∧ isSubset t f at he
  refine ⟨p,hp.bounded_by (fun u t ht => (he u t ht).1),?_⟩
  rintro u v t ⟨hu,hv⟩
  obtain ⟨_,ht,b,f,hub,hbf,htf⟩ := he u t hu
  obtain ⟨_,_,c,r,hvc,hcr,htr⟩ := he v t hv
  have hfon : functionOn F S := ⟨_,h.binaryMap.map⟩
  have hb := (h.binaryMap.source b).mp (hfon.domain hbf)
  have hf := h.binaryMap.output hbf
  have hr := h.binaryMap.output hcr
  have hf' : groundRestriction t f i := ⟨⟨_,ht⟩,htf⟩
  have hfr := hf'.same ⟨hf'.1,htr⟩ ⟨_,hf⟩ ⟨_,hr⟩
  have hbc := h.reflect hbf hcr hfr
  have hu' : groundRestriction u b i := ⟨⟨_,(hV u (hp.domain hu)).1⟩,hub⟩
  have hv' := (hV v (hp.domain hv)).1
  exact hu'.unique ⟨_,hb⟩ ⟨⟨_,hv'⟩,hbc.subset_graph hv' hvc⟩

/-- The pullback is one set in the same model as Y. Every prefix of
every admitted branch is captured, not just one selected branch. -/
theorem pullback_slalom (h : groundOutputMap w A B d X L a y S F)
    (hY : groundSlalom w g Y) :
    ∃ Z, groundSlalom w g Z ∧
      (∀ i V, graphAt Z i V → ∀ u, belongs u V → functionGraph u i B) ∧
      ∀ b f, graphAt F b f → ∀ i, belongs i w → groundListAdmits w Y f i →
        ∀ u, groundRestriction u b i → ∀ V, graphAt Z i V → belongs u V := by
  let φ : Code 7 := allQ (iffQ (belongsF 7 6) (belongsF 7 0 ⊓
    (functionGraphF 7 5 1 ⊓ exQ (exQ (isSubsetF 7 8 ⊓
      (graphAtF 2 8 9 ⊓ groundListAdmitsF 3 4 9 5))))))
  obtain ⟨Z,hZ,he⟩ := ground_uniformize w φ ![A,B,F,w,Y] (by
    intro i _
    let ψ : Code 6 := functionGraphF 5 4 0 ⊓ exQ (exQ
      (isSubsetF 5 6 ⊓ (graphAtF 1 6 7 ⊓ groundListAdmitsF 2 3 7 4)))
    obtain ⟨V,hV⟩ := ground_separate A ψ ![B,F,w,Y,i]
    simp only [φ,ψ,allQ,iffQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_iff,
      BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
      realize_functionGraph,realize_isSubset,realize_graphAt,realize_groundListAdmits] at hV ⊢
    exact ⟨V,hV⟩)
  simp only [φ,allQ,iffQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_iff,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
    realize_functionGraph,realize_isSubset,realize_graphAt,realize_groundListAdmits] at he
  change ∀ i V, graphAt Z i V → ∀ u, belongs u V ↔ belongs u A ∧ functionGraph u i B ∧
    ∃ b f, isSubset u b ∧ graphAt F b f ∧ groundListAdmits w Y f i at he
  refine ⟨Z,⟨hZ,?_⟩,fun i V hv u hu => ((he i V hv u).mp hu).2.1,?_⟩
  · intro i V hV r hr
    obtain ⟨D,hD,_⟩ := hY.1.entry (hZ.domain hV)
    exact (h.listed_inputs_embed hD hY.1 (fun u hu =>
      ((he i V hV u).mp hu).2)).trans (hY.2 i D hD r hr)
  · intro b f hbf i hi had u hu V hv
    have hfon : functionOn F S := ⟨_,h.binaryMap.map⟩
    have hb := (h.binaryMap.source b).mp (hfon.domain hbf)
    obtain ⟨s,hs,hsb⟩ := ground_real_initial h.binaryMap.omega hb hi
    obtain rfl := hu.unique ⟨_,hb⟩ ⟨⟨_,hs⟩,hsb⟩
    exact (he i V hv u).mpr ⟨(h.coding.words u).mpr ⟨i,hi,hs⟩,hs,b,f,hsb,hbf,had⟩

end groundOutputMap
end Michael.Internal
