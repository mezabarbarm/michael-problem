module

public import Michael.Model.GroundTailFactorEnumerate
public import Michael.Model.GroundAllIntervals

/-!
# Simultaneous internal charts for arbitrary countable clocks

The active order at each cut comes from the checked book. Its
projection is defined in the extension by literal restriction.
The observation property is derived for every cut, including γ.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]

/-- Inputs needed at the successive pairs of cuts. Nothing is assumed
about the order at the final limit. -/
structure GroundTailIntervals (w J A D : M) : Prop where
  tops : ∀ n P R, graphAt A n P → graphAt D n R → ∃ c, forcingOrder P R c
  laver : ∀ n P R, graphAt A n P → graphAt D n R → groundLaver P R w
  next : ∀ n l i P R Q Z, isSuccessor n l → graphAt J n i → graphAt A n P →
    graphAt D n R → graphAt A l Q → graphAt D l Z → ∃ τ, groundHistoryProjection τ Q P i ∧
      GroundProjection τ Q Z P R ∧ ∀ c (ho : forcingOrder P R c) (G : Set M)
        (hg : GroundGeneric P R G) Q' Z', GroundFactor hg ho τ Q Z Q' Z' →
        groundLaver Q' Z' (hg.embed ho w)

variable {P R t T C w W K κ I S L γ δ σ X Y m : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {U B J A D E : hg.Extension ho.preorder}

def groundTailOrderBook (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (T C w γ : M) (J A D : hg.Extension ho.preorder) : Prop :=
  ∀ n i Q Z, graphAt J n i → graphAt A n Q → graphAt D n Z →
    ∃ a S' L' π, i = hg.embed ho a ∧ groundLayer T C w a S' L' ∧
      groundHistoryProjection π S' P γ ∧ GroundFactor hg ho π S' L' Q Z

theorem GroundFactor.active_functions
    (k : GroundFactor hg ho σ S L U B) (hl : groundLayer T C w δ S L) :
    ∀ x, belongs x U → functionOn x (hg.embed ho δ) := by
  intro x hx
  obtain ⟨s,_,_,_,rfl⟩ := (k.carrier _).mp hx
  obtain ⟨Z,hZ⟩ := (k.history_of_member hl hx).1.1
  exact ⟨_,hg.embed_function ho hZ⟩

variable [Countable M]

theorem groundSumIteration.tail_charts
    (h : groundSumIteration w K κ C T X Y m) (hs : groundIndexSystem w W K κ I C)
    (hγl : groundLayer T C w γ P R) (hγ : ordinalSet γ) (hδ : ordinalSet δ)
    (hγδ : isSubset γ δ) (hδκ : isSubset δ κ)
    (hl : groundLayer T C w δ S L) (hσ : groundHistoryProjection σ S P γ)
    (k : GroundFactor hg ho σ S L U B) (hm : groundMasterSupply P R w)
    (hj : functionGraph J (hg.embed ho w) (hg.embed ho δ))
    (hbase : ∀ n i, graphAt J n i → isSubset (hg.embed ho γ) i)
    (hcof : ∀ d, belongs d (hg.embed ho δ) → ∃ n i, graphAt J n i ∧ belongs d i)
    (hstep : ∀ n m i j, isSuccessor n m → graphAt J n i → graphAt J m j → belongs i j) :
    ∃ A D E, GroundTailCharts (hg.embed ho w) (hg.embed ho γ) (hg.embed ho δ) U B J A D E ∧
      groundTailOrderBook hg ho T C w γ J A D := by
  let _ := hg.zfc ho
  obtain ⟨A,D,hA,hD,book⟩ := GroundGeneric.tail_orders hs h.1 hγl hγ hδ hδκ hj hbase
  have jon : functionOn J (hg.embed ho w) := ⟨_,hj⟩
  have entry (n i Q Z) (hi : graphAt J n i) (hQ : graphAt A n Q) (hZ : graphAt D n Z) :
      ∃ ρ, GroundTailChart (hg.embed ho w) (hg.embed ho γ) i U B Q Z ρ := by
    obtain ⟨a,S',L',π,rfl,ha,hπ,f⟩ := book n i Q Z hi hQ hZ
    have had := (hg.embed_mem ho a δ).mp (hj.value (jon.domain hi) hi)
    have hao := hδ.member had
    have hsub := hδ.1 _ had
    obtain ⟨τ,hτ,_⟩ := ground_history_projection hl.1 ha.1 hsub
    have hτp := hτ.projection hs.omega hs.alphabet h.1 hδκ hsub hao.1 hl.1 ha.1 hl.2 ha.2
    obtain ⟨ρ,z⟩ := f.tail_history k hτp hl.1 hπ hσ hτ
    exact ⟨ρ,h.tail_chart hs hl ha hγl hγ hδ hγδ hao hsub hδκ hτ hπ hσ f k z hm⟩
  obtain ⟨E,hE,hE'⟩ := ground_uniformize (hg.embed ho w)
    (exQ (exQ (graphAtF 0 3 5 ⊓ (graphAtF 1 3 6 ⊓ groundHistoryProjectionF 4 2 6 5))))
    ![J,A,U] (by
      intro n hn
      obtain ⟨i,hi,_⟩ := jon.entry hn
      obtain ⟨Q,hQ,_⟩ := hA.entry hn
      obtain ⟨Z,hZ,_⟩ := hD.entry hn
      obtain ⟨ρ,c⟩ := entry n i Q Z hi hQ hZ
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_groundHistoryProjection]
      exact ⟨ρ,i,Q,hi,hQ,c.restrict⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundHistoryProjection] at hE'
  change ∀ n ρ, graphAt E n ρ → ∃ i Q, graphAt J n i ∧ graphAt A n Q ∧
    groundHistoryProjection ρ U Q i at hE'
  refine ⟨A,D,E,⟨hj,hA,hD,hE,hbase,hcof,hstep,?_⟩,book⟩
  intro n i Q Z ρ hi hQ hZ hρ
  obtain ⟨i',Q',hi',hQ',hp⟩ := hE' n ρ hρ
  obtain rfl := jon.single hi hi'
  obtain rfl := hA.single hQ hQ'
  obtain ⟨ρ',c⟩ := entry n _ _ Z hi hQ hZ
  have e : ρ' = ρ := by
    apply (show functionOn ρ' U from ⟨_,c.projection.graph⟩).ext ⟨_,hp.1⟩
    intro u hu a
    constructor
    · intro ha
      obtain ⟨b,_,hb,_⟩ := hp.1.2 u hu
      exact (hp.2 _ _ hb).unique (k.active_functions hl u hu) (c.restrict.2 _ _ ha) ▸ hb
    · intro ha
      obtain ⟨b,_,hb,_⟩ := c.projection.graph.2 u hu
      exact (c.restrict.2 _ _ hb).unique (k.active_functions hl u hu) (hp.2 _ _ ha) ▸ hb
  exact e ▸ c

end Michael.Internal
