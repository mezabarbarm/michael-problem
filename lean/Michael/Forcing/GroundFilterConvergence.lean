module

public import Michael.Forcing.GroundFilterDigits

/-! # Convergence on every internally finite prefix -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundPrefixClosed (K B w : M) : Prop :=
  ∀ f, belongs f B → (∀ m, belongs m w →
    ∃ g, belongs g K ∧ samePrefix f g m) → belongs f K

def groundPrefixClosedF (K B w : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) B.castSucc)
    (impQ (allQ (impQ (belongsF (Fin.last (n+1)) w.castSucc.castSucc)
      (exQ (belongsF (Fin.last (n+2)) K.castSucc.castSucc.castSucc ⊓
        samePrefixF (Fin.last n).castSucc.castSucc (Fin.last (n+2))
          (Fin.last (n+1)).castSucc)))) (belongsF (Fin.last n) K.castSucc)))

theorem realize_groundPrefixClosed (K B w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundPrefixClosedF K B w).Realize e v ↔ groundPrefixClosed (v K) (v B) (v w) := by
  simp only [groundPrefixClosedF,groundPrefixClosed,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_samePrefix,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {K U B w f : M}

theorem ultrafilterOn.digit_convergence (hu : ultrafilterOn K U) (hw : omegaSet w)
    (hK : ∀ g, belongs g K → functionGraph g w w) (hf : functionGraph f w w)
    (hchosen : ∀ i, belongs i w → ∀ a, graphAt f i a → groundChosenDigit U i a) :
    groundFilterLimit U w f := by
  intro m hm
  let φ : Code 4 := belongsF 3 0 ⊓ allQ (impQ (belongsF 4 3)
    (exQ (graphAtF 1 2 5 ⊓ graphAtF 4 2 5)))
  obtain ⟨G,hG,hG'⟩ := ground_uniformize m φ ![U,f] (by
    intro i hi
    have hiw := hw.transitive m hm i hi
    obtain ⟨a,_,hia,_⟩ := hf.2 i hiw
    obtain ⟨D,hDU,hD⟩ := hchosen i hiw a hia
    refine ⟨D,?_⟩
    simp only [φ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    exact ⟨hDU,fun g hg => ⟨a,hia,hD g hg⟩⟩)
  have hg (i D : M) (hiD : graphAt G i D) : belongs D U ∧
      ∀ g, belongs g D → ∃ a, graphAt f i a ∧ graphAt g i a := by
    have h := hG' i D hiD
    simp only [φ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_graphAt] at h
    exact h
  obtain ⟨L,hL,_⟩ := hG.range
  have hLf : groundFinite L w := (groundFinite.omega_member hm).image (hG.onto hL)
  have hLU : isSubset L U := by
    intro D hD
    obtain ⟨i,hiD⟩ := (hL D).mp hD
    exact (hg i D hiD).1
  obtain ⟨W,hWU,hW⟩ := hu.finite_intersection hw hLf hLU
  refine ⟨W,hWU,fun g hgW i hi a => ?_⟩
  have hiw := hw.transitive m hm i hi
  obtain ⟨D,hiD,_⟩ := hG.entry hi
  have hgD := ((hW g).mp hgW).2 D ((hL D).mpr ⟨i,hiD⟩)
  obtain ⟨b,hfb,hgb⟩ := (hg i D hiD).2 g hgD
  constructor
  · intro hfa
    exact (hf.single hiw hfb hfa) ▸ hgb
  · intro hga
    exact ((hK g (hu.typed W hWU g hgW)).single hiw hgb hga) ▸ hfb

theorem groundPrefixClosed.compact (hclosed : groundPrefixClosed K B w)
    (hw : omegaSet w) (hB : baireSpace B w) (hKB : isSubset K B)
    (hfinite : groundCoordinateFinite K w) : baireCompact K B w := by
  have hK (g : M) (hg : belongs g K) : functionGraph g w w := (hB g).mp (hKB g hg)
  apply ground_baire_compact_of_ultrafilters hw hKB
  intro U hU
  obtain ⟨f,hf,hchosen⟩ := hU.digit_function hw hK hfinite
  have hlimit := hU.digit_convergence hw hK hf (fun i hi a ha => (hchosen i hi a).mp ha)
  refine ⟨f,hclosed f ((hB f).mpr hf) ?_,hlimit⟩
  intro m hm
  obtain ⟨D,hDU,hD⟩ := hlimit m hm
  obtain ⟨g,hg⟩ := hU.nonempty hDU
  exact ⟨g,hU.typed D hDU g hg,hD g hg⟩

end Michael.Internal
