module

public import Michael.Model.GroundQuotientLayerMasters
public import Michael.Model.GroundTailFactorHistory

/-! # The concrete fixed-generic Laver reduction -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {T C w W I κ K H Y t P R b γ : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}

/-- It suffices to establish Laver at genuine countably cofinal limit
quotients, and only when the shorter quotients over the same generic
already have Laver. All other cases are discharged for the history
iteration without assuming properness of an arbitrary quotient. -/
theorem groundSumIteration.factor_laver_of_countable_limits
    (h : groundSumIteration w K κ C T H Y t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply H Y w)
    (hγ : belongs γ κ) (hγl : groundLayer T C w γ P R)
    (hlimit : ∀ β, belongs β κ → belongs γ β → (∀ i, ¬isSuccessor i β) →
      (∃ A, isSubset A β ∧ embeds A w ∧ ∀ i, belongs i β → ¬isSubset A i) →
      (∀ i, belongs i β → isSubset γ i →
        ∀ S L π Q Z, groundLayer T C w i S L → groundHistoryProjection π S P γ →
          GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w)) →
      ∀ S L π Q Z, groundLayer T C w β S L → groundHistoryProjection π S P γ →
        GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w)) :
    ∀ β, isSubset β κ → ordinalSet β → isSubset γ β →
      ∀ S L π Q Z, groundLayer T C w β S L → groundHistoryProjection π S P γ →
        GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w) := by
  intro β hβκ hβo hγβ S L π Q Z hβl hπ hf
  by_contra hn
  have hκ := hs.second.cardinal.1
  have hγo := hκ.member hγ
  have hzero (S L π : M) (Q Z : hg.Extension ho.preorder)
      (hl : groundLayer T C w γ S L) (hπ' : groundHistoryProjection π S P γ)
      (hf' : GroundFactor hg ho π S L Q Z) : groundLaver Q Z (hg.embed ho w) :=
    hf'.history_self_laver hγl hl hπ'
  have hstep (i j : M) (hγi : isSubset γ i) (hj : isSuccessor i j)
      (hjκ : isSubset j κ)
      (ih : ∀ U V σ A B, groundLayer T C w i U V → groundHistoryProjection σ U P γ →
        GroundFactor hg ho σ U V A B → groundLaver A B (hg.embed ho w))
      (S L π : M) (Q Z : hg.Extension ho.preorder)
      (hjl : groundLayer T C w j S L) (hπ' : groundHistoryProjection π S P γ)
      (hf' : GroundFactor hg ho π S L Q Z) : groundLaver Q Z (hg.embed ho w) :=
    h.factor_laver_step hs hm (hjκ i ((hj i).mpr (.inr rfl))) hj hγo hγi hγl hjl hπ' hf' ih
  obtain ⟨d,hd,hγd,hlim,hcd,⟨S',L',π',Q',Z',hdl,hπ',hf',hn'⟩,ih⟩ :=
    h.first_bad_actual_countable hg ho hs hm hγ hγl hzero hstep
      ⟨β,hβκ,hβo,hγβ,S,L,π,Q,Z,hβl,hπ,hf,hn⟩
  exact hn' (hlimit d hd hγd hlim hcd ih S' L' π' Q' Z' hdl hπ' hf')

end Michael.Internal
