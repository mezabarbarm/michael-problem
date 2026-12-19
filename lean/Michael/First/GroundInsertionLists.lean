module

public import Michael.First.GroundInsertionRealizeProjection

/-! # Pruning a slalom by internal compactness

A word s that extends to a point in K passing every bounded initial set
of tests (with the point allowed to depend on that bound) extends to
one point of K passing the entire slalom. This statement is internal;
in particular the index bound need not be a standard integer.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundListAdmits (w Y f i : M) : Prop :=
  ∃ D u, graphAt Y i D ∧ belongs u D ∧ functionGraph u i w ∧ isSubset u f

def groundListAdmitsF (w Y f i : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc
  let D := (Fin.last n).castSucc
  let u := Fin.last (n+1)
  exQ (exQ (graphAtF (l Y) (l i) D ⊓ (belongsF u D ⊓
    (functionGraphF u (l i) (l w) ⊓ isSubsetF u (l f)))))

theorem realize_groundListAdmits (w Y f i : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundListAdmitsF w Y f i).Realize e v ↔ groundListAdmits (v w) (v Y) (v f) (v i) := by
  simp only [groundListAdmitsF,groundListAdmits,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,realize_functionGraph,
    realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {K C w T m s Y : M}

theorem groundBranches.realize_lists (hK : groundBranches K C w T)
    (hw : omegaSet w) (hC : baireSpace C w) (hfin : groundFiniteLevels T w)
    (hm : belongs m w) (hs : functionGraph s m w)
    (h : ∀ k, belongs k w → ∃ g, belongs g K ∧ isSubset s g ∧
      ∀ i, belongs i k → groundListAdmits w Y g i) :
    ∃ f, belongs f K ∧ isSubset s f ∧ ∀ i, belongs i w → groundListAdmits w Y f i := by
  let φ : Code 6 := belongsF 5 0 ⊓ (isSubsetF 1 5 ⊓
    allQ (impQ (belongsF 6 4) (groundListAdmitsF 2 3 5 6)))
  obtain ⟨Z,hZ,hv⟩ := ground_uniformize w φ ![K,s,w,Y] (by
    intro k hk
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_isSubset,realize_groundListAdmits]
    exact h k hk)
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_isSubset,realize_groundListAdmits] at hv
  change ∀ k g, graphAt Z k g → belongs g K ∧ isSubset s g ∧
    ∀ i, belongs i k → groundListAdmits w Y g i at hv
  obtain ⟨f,hf,hcl⟩ := ground_cluster hw hZ
    (fun k g hkg => (hC g).mp ((hK g).mp (hv k g hkg).1).1) (by
      intro i hi
      obtain ⟨D,hD,hv'⟩ := hK.coordinateFinite hw hC hfin i hi
      refine ⟨D,hD,?_⟩
      rintro k x ⟨g,hkg,hgx⟩
      exact hv' g (hv _ _ hkg).1 x hgx)
  refine ⟨f,hK.closed f ((hC f).mpr hf) ?_,?_,?_⟩
  · intro i hi
    obtain ⟨k,g,hkg,_,hfg⟩ := hcl i hi
    exact ⟨g,(hv _ _ hkg).1,hfg⟩
  · obtain ⟨k,g,hkg,_,hfg⟩ := hcl m hm
    exact hfg.subset_graph hs (hv _ _ hkg).2.1
  · intro i hi
    obtain ⟨k,g,hkg,hik,hfg⟩ := hcl i hi
    obtain ⟨D,u,hD,hu,hui,hug⟩ := (hv _ _ hkg).2.2 i hik
    exact ⟨D,u,hD,hu,hui,hfg.subset_graph hui hug⟩

end Michael.Internal
