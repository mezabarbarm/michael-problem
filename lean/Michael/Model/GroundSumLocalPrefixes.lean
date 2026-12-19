module

public import Michael.Model.GroundSumLocalSystems
public import Michael.Model.GroundSumLocalInduction
public import Michael.Model.GroundSumShorterIntervals

/-! # Tagged master advancement for all intervals in the sum iteration

The common hull is chosen before any of the requests. The proof of
absolute Laver now needs only the assertion about genuine shorter
quotients. It does not assume this assertion at the limit itself. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]

variable [Countable M]
variable {T C w W I K κ H Z t D V A γ : M}

theorem groundSumIteration.prefix_advances (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (ha : groundHistoryParameters κ C w D V A)
    (hγ : isSubset γ κ) : groundClosedSets w A (groundPrefixAdvances T C w γ) := by
  apply (h.local_systems hs ha).imp
  intro U _ _ hm i j hij hj hiu hju P R Q Y π hP hQ hπ
  have hjκ := hγ _ hj
  have hjo := hm.ordinal.member hjκ
  exact hm.tagged_all hjo (hm.ordinal.1 j hjκ) hju i (hjo.member hij) (hjo.1 i hij) hiu
    P R hP Q Y hQ π hπ

theorem groundSumIteration.laver_of_shorter_quotients
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C)
    (hblocks : ∀ γ, belongs γ κ → isSubset w γ → (∀ i, ¬isSuccessor i γ) →
      (∃ A, isSubset A γ ∧ embeds A w ∧ ∀ b, belongs b γ → ¬isSubset A b) →
      (∀ i, belongs i γ → ∀ P R, groundLayer T C w i P R → groundLaver P R w) →
      groundPrefixIntervals T C w γ) :
    groundLaver H Z w := by
  apply h.laver_of_shorter_intervals hs
  intro γ hγκ hwγ hl hc ih
  obtain ⟨D,V,A,ha⟩ := ground_history_parameters hs.alphabet hs.second.cardinal.1 w
  exact ⟨hblocks γ hγκ hwγ hl hc ih,D,V,A,ha,h.prefix_advances hs ha (hs.second.cardinal.1.1 γ hγκ)⟩

end Michael.Internal
