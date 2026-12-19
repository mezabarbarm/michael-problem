module

public import Michael.Forcing.GroundRelativeLaverPredensityIntervals
public import Michael.Forcing.GroundTailFactor

/-! # Two hulls on opposite sides of the same generic filter

An old relation J reads a new set of labels by taking its trace on
the filter. No assertion that this set itself is old is required.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π T K σ τ w E A D p q s r a d F J x y : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z B Y ρ U X : hg.Extension ho.preorder}

structure groundFactorHull (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
    (S E : M) (Q Z U : hg.Extension ho.preorder) : Prop where
  points : ∀ x, belongs x S → (belongs x E ↔ belongs (hg.embed ho x) U)
  trace : ∀ D, belongs D E → isSubset D S → ∀ D',
    intersectionSet D' Q (hg.embed ho D) → belongs D' U
  names : ∀ D', belongs D' U → groundDense Q Z D' →
    ∃ J, belongs J E ∧ ∀ x, belongs x S →
      (belongs (hg.embed ho x) D' ↔ ∃ d ∈ G, graphAt J x d)

/-- Localize a property known on all active refinements to a single
old cone. This lemma is applied only to internal sets of conditions. -/
theorem GroundFactor.localize (f : GroundFactor hg ho π S L Q Z)
    (_hp : belongs (hg.embed ho p) Q)
    (hD : ∀ r, graphAt Z (hg.embed ho r) (hg.embed ho p) → belongs r D) :
    ∃ a ∈ G, ∀ r d, graphAt π r d → graphAt R d a → graphAt L r p → belongs r D := by
  obtain ⟨C,hC⟩ := ground_separate P
    (exQ (graphAtF 0 5 4 ⊓ (graphAtF 1 5 2 ⊓ notQ (belongsF 5 3)))) ![π,L,p,D]
  simp only [exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,BoundedFormula.realize_not,
    realize_graphAt,realize_belongs] at hC
  change ∀ d, belongs d C ↔ belongs d P ∧ ∃ r, graphAt π r d ∧ graphAt L r p ∧
    ¬ belongs r D at hC
  rcases hg.meet_or_avoid ho.preorder C with ⟨d,hd,hdc⟩|⟨a,ha,havoid⟩
  · obtain ⟨_,r,hrd,hrp,hno⟩ := (hC d).mp hdc
    exact (hno (hD _ (f.up (f.active.mpr ⟨d,hd,hrd⟩) hrp))).elim
  · refine ⟨a,ha,?_⟩
    intro r d hrd hda hrp
    by_contra hn
    exact havoid d hda ((hC _).mpr ⟨(ho.2.1 _ _ hda).1,r,hrd,hrp,hn⟩)

/-- The local master over the new hull yields old master conditions
below a suitable member of G; the conclusion is simultaneous in D. -/
theorem groundFactorHull.old_master (h : groundFactorHull hg ho S E Q Z U)
    (f : GroundFactor hg ho π S L Q Z) (hp : belongs (hg.embed ho p) Q)
    (hm : groundMasterOn Q Z U (hg.embed ho p)) :
    ∃ a ∈ G, ∀ q d, graphAt π q d → graphAt R d a → graphAt L q p →
      groundMasterOn S L E q := by
  obtain ⟨C,hC⟩ := ground_separate S (allQ (impQ (belongsF 4 0) (impQ (groundDenseF 1 2 4)
    (exQ (belongsF 5 0 ⊓ (belongsF 5 4 ⊓ groundCompatibleF 2 3 5)))))) ![E,S,L]
  simp only [allQ,impQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,realize_groundDense,
    realize_groundCompatible] at hC
  change ∀ r, belongs r C ↔ belongs r S ∧ ∀ D, belongs D E → groundDense S L D →
    ∃ d, belongs d E ∧ belongs d D ∧ groundCompatible L r d at hC
  obtain ⟨a,ha,hcone⟩ := f.localize (D := C) hp (by
    intro r hrp
    refine (hC r).mpr ⟨(f.order.2.1 _ _ (f.down hrp)).1,?_⟩
    intro D hd hD
    obtain ⟨D',hd',he⟩ := f.trace_dense hD
    obtain ⟨d,hdu,hdd,z,hzr,hzd⟩ := hm D' (h.trace D hd hD.1 D' he) hd' _ hrp
    obtain ⟨d,hdD,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp ((he _).mp hdd).2
    obtain ⟨z,_,_,_,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hzr).1
    exact ⟨d,(h.points d (hD.1 _ hdD)).mpr hdu,hdD,z,f.down hzr,f.down hzd⟩)
  refine ⟨a,ha,?_⟩
  intro q d hqd hda hqp D hd hD r hrq
  obtain ⟨u,_,hru,_⟩ := f.projection.graph.2 r (f.order.2.1 _ _ hrq).1
  exact ((hC r).mp (hcone r u hru (ho.2.2.1 _ _ _ (f.projection.mono hru hqd hrq) hda)
    (f.order.2.2 _ _ _ hrq hqp))).2 D hd hD

end Michael.Internal
