module

public import Michael.Model.GroundTailFactorObserve

/-!
# A chart at one cut in the extension

This interface separates the set of old active conditions, on which
literal restriction is defined, from the collection of new readings
with countable range. The latter need not be in the original model.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w γ i j δ S L P R Q Z π σ τ : M}

structure GroundTailChart (w γ i S L P R π : M) : Prop where
  order : preorderOn P R
  projection : GroundProjection π S L P R
  restrict : groundHistoryProjection π S P i
  observe : ∀ p V H b, belongs p P → groundThread P R π H V →
      groundProjectedPredense R π H p → isSubset H S → embeds H w →
      belongs b S → (∀ d s, graphAt V d s → graphAt L s b) →
      ∃ y, groundTailObservation L γ b R π p V y

/-- Uniform data at countably many cuts. The three maps A,D,E
store the carrier, order, and projection from the long order. -/
structure GroundTailCharts (w γ δ S L J A D E : M) : Prop where
  cuts : functionGraph J w δ
  carriers : functionOn A w
  orders : functionOn D w
  maps : functionOn E w
  base : ∀ n i, graphAt J n i → isSubset γ i
  cofinal : ∀ d, belongs d δ → ∃ n i, graphAt J n i ∧ belongs d i
  strict : ∀ n m i j, isSuccessor n m → graphAt J n i → graphAt J m j → belongs i j
  atCut : ∀ n i P R π, graphAt J n i → graphAt A n P → graphAt D n R → graphAt E n π →
    GroundTailChart w γ i S L P R π

theorem groundHistoryProjection.compose_functions
    (hπ : groundHistoryProjection π S P i)
    (hσ : groundHistoryProjection σ S Q j)
    (hτ : groundHistoryProjection τ Q P i)
    (hh : ∀ x, belongs x S → functionOn x δ) :
    ∀ x d a, graphAt σ x d → graphAt τ d a → graphAt π x a := by
  intro x d a hxd hda
  have hx := (show functionOn σ S from ⟨Q,hσ.1⟩).domain hxd
  obtain ⟨c,_,hc,_⟩ := hπ.1.2 _ hx
  have eq := (hπ.2 _ _ hc).unique (hh x hx) ((hτ.2 _ _ hda).trans (hσ.2 _ _ hxd))
  exact eq ▸ hc

variable {t Y X K κ C T W₀ I A B m : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {Q₀ Z₀ U₀ J₀ ρ : hg.Extension ho.preorder}
variable [Countable M]

theorem groundSumIteration.tail_chart
    (h : groundSumIteration w K κ C T X Y m) (hs : groundIndexSystem w W₀ K κ I C)
    (hl : groundLayer T C w δ S L) (hi : groundLayer T C w i A B)
    (hγl : groundLayer T C w γ P R) (hγ : ordinalSet γ) (hδ : ordinalSet δ)
    (hγδ : isSubset γ δ) (hio : ordinalSet i) (hid : isSubset i δ) (hδκ : isSubset δ κ)
    (hτ : groundHistoryProjection τ S A i)
    (hπ : groundHistoryProjection π A P γ) (hσ : groundHistoryProjection σ S P γ)
    (ki : GroundFactor hg ho π A B Q₀ Z₀) (k : GroundFactor hg ho σ S L U₀ J₀)
    (z : GroundTailFactor hg ho τ U₀ J₀ Q₀ Z₀ ρ)
    (hm : groundMasterSupply P R w) :
    GroundTailChart (hg.embed ho w) (hg.embed ho γ) (hg.embed ho i) U₀ J₀ Q₀ Z₀ ρ := by
  refine ⟨ki.preorder,z.projection,z.restriction hτ,?_⟩
  intro p V H b hp hv hd hH hs' hb hr
  exact h.observe_thread hs hl hi hγl hγ hδ hγδ hio hid hδκ hτ hπ hσ ki k z hm
    hp hv hd hH hs' hb hr

end Michael.Internal
