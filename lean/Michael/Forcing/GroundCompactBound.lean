module

public import Michael.Forcing.GroundRankReduction

/-! # A compact Baire subspace has a pointwise upper bound in the ground model -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundCoordinateBound (K i b : M) : Prop :=
  ∀ f, belongs f K → ∀ a, graphAt f i a → belongs a b

def groundCoordinateBoundF (K i b : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) K.castSucc)
    (allQ (impQ (graphAtF (Fin.last n).castSucc i.castSucc.castSucc (Fin.last (n+1)))
      (belongsF (Fin.last (n+1)) b.castSucc.castSucc))))

theorem realize_groundCoordinateBound (K i b : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundCoordinateBoundF K i b).Realize e v ↔ groundCoordinateBound (v K) (v i) (v b) := by
  simp only [groundCoordinateBoundF,groundCoordinateBound,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs,
    realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {K B w : M}

theorem groundCoordinateFinite.bound (hfin : groundCoordinateFinite K w)
    (hw : omegaSet w) (hK : ∀ f, belongs f K → functionGraph f w w) :
    ∃ g, functionGraph g w w ∧ ∀ i b, graphAt g i b → groundCoordinateBound K i b := by
  have hbound (i : M) (hi : belongs i w) : ∃ b, belongs b w ∧ groundCoordinateBound K i b := by
    obtain ⟨A,hAf,hA⟩ := hfin i hi
    obtain ⟨D,hD,_⟩ := ground_intersection_set A w
    have hDf : groundFinite D w := hAf.of_subset (fun a ha => ((hD a).mp ha).1)
    obtain ⟨b,hb,hDb⟩ := hDf.bounded hw (fun a ha => ((hD a).mp ha).2)
    exact ⟨b,hb,fun f hf a hfa => hDb a
      ((hD a).mpr ⟨hA f hf a hfa,(hK f hf).value hi hfa⟩)⟩
  obtain ⟨g,hg,hg'⟩ := ground_uniformize w
    (belongsF 3 0 ⊓ groundCoordinateBoundF 1 2 3) ![w,K] (by
      intro i hi
      obtain ⟨b,hb,hbound⟩ := hbound i hi
      refine ⟨b,?_⟩
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundCoordinateBound]
      exact ⟨hb,hbound⟩)
  have he (i b : M) (hib : graphAt g i b) : belongs b w ∧ groundCoordinateBound K i b := by
    have h := hg' i b hib
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundCoordinateBound] at h
    exact h
  obtain ⟨Y,hgY⟩ := hg
  exact ⟨g,hgY.restrict_range (fun i b hib => (he i b hib).1),
    fun i b hib => (he i b hib).2⟩

theorem baireCompact.eventual_bound (hk : baireCompact K B w) (hw : omegaSet w)
    (hB : baireSpace B w) (hKB : isSubset K B) :
    ∃ g, belongs g B ∧ ∀ f, belongs f K → groundEventuallyLE f g w := by
  obtain ⟨g,hg,hbound⟩ := (hk.coordinateFinite hw hB hKB).bound hw
    (fun f hf => (hB f).mp (hKB f hf))
  obtain ⟨N,hN,_⟩ := hw.1.1
  refine ⟨g,(hB g).mpr hg,fun f hf => ⟨N,hN,fun i hi _ a b hfa hgb => ?_⟩⟩
  exact (hw.member_ordinal (hg.value hi hgb)).1 a (hbound i b hgb f hf a hfa)

end Michael.Internal
