module

public import Michael.Model.GroundQuotientFirstFailure
public import Michael.Model.GroundSumRelativeLaverCofinality

/-! # Transfer masters to arbitrary old layers before factoring -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w W I κ K H Y t S L β : M}

theorem groundSumIteration.layer_master_supply
    (h : groundSumIteration w K κ C T H Y t)
    (hs : groundIndexSystem w W K κ I C)
    (hm : groundMasterSupply H Y w)
    (hβκ : isSubset β κ) (hβo : ordinalSet β)
    (hl : groundLayer T C w β S L) : groundMasterSupply S L w := by
  obtain ⟨π,hπ,_⟩ := ground_history_projection h.2.2.1 hl.1 hβκ
  have hf := hπ.projection hs.omega hs.alphabet h.1 (fun _ e => e) hβκ hβo.1
    h.2.2.1 hl.1 h.2.2.2.1 hl.2
  have honto : surjectiveGraph π H S := by
    refine ⟨hπ.1,?_⟩
    intro a ha
    obtain ⟨p,⟨hp,hr,_,_⟩,_⟩ := ((hl.1 _).mp ha).extend hs.omega hs.alphabet
      (fun _ e => e) hβκ
    exact ⟨p,(h.2.2.1 p).mpr hp,(hπ.at_iff h.2.2.1 ((h.2.2.1 p).mpr hp) a).mpr hr⟩
  exact hf.masters h.2.2.2.2.2.preorder honto hm

variable [Countable M]
variable {P R b γ : M} {G : Set M}
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R b)

/-- Fixed-generic induction reduces all remaining failures to a proper
limit of internal countable cofinality. The base and successor are
stated as parameters so that the reduction is independent of the local
proof of the Laver property at each iterand. -/
theorem groundSumIteration.first_bad_actual_countable
    (h : groundSumIteration w K κ C T H Y t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply H Y w)
    (hγ : belongs γ κ) (hγl : groundLayer T C w γ P R)
    (hzero : ∀ S L π Q Z, groundLayer T C w γ S L → groundHistoryProjection π S P γ →
      GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w))
    (hstep : ∀ i j, isSubset γ i → isSuccessor i j → isSubset j κ →
      (∀ U V σ A B, groundLayer T C w i U V → groundHistoryProjection σ U P γ →
        GroundFactor hg ho σ U V A B → groundLaver A B (hg.embed ho w)) →
      ∀ S L π Q Z, groundLayer T C w j S L → groundHistoryProjection π S P γ →
        GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w))
    (hex : ∃ β, isSubset β κ ∧ ordinalSet β ∧ isSubset γ β ∧
      ∃ S L π Q Z, groundLayer T C w β S L ∧ groundHistoryProjection π S P γ ∧
        GroundFactor hg ho π S L Q Z ∧ ¬ groundLaver Q Z (hg.embed ho w)) :
    ∃ β, belongs β κ ∧ belongs γ β ∧ (∀ i, ¬isSuccessor i β) ∧
      (∃ A, isSubset A β ∧ embeds A w ∧ ∀ i, belongs i β → ¬isSubset A i) ∧
      (∃ S L π Q Z, groundLayer T C w β S L ∧ groundHistoryProjection π S P γ ∧
        GroundFactor hg ho π S L Q Z ∧ ¬ groundLaver Q Z (hg.embed ho w)) ∧
      ∀ i, belongs i β → isSubset γ i →
        ∀ S L π Q Z, groundLayer T C w i S L → groundHistoryProjection π S P γ →
          GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w) := by
  have hκ := hs.second.cardinal.1
  have hγo := hκ.member hγ
  obtain ⟨β,hβκ,hβo,hγβ,⟨S,L,π,Q,Z,hl,hπ,hf,hbad⟩,ih⟩ :=
    hg.first_bad_tail ho hs h.1 hγl hγo hκ (fun _ e => e) hex
  have hγm : belongs γ β := by
    rcases ground_ordinal_compare hγo hβo with hlt | rfl | hlt
    · exact hlt
    · exact (hbad (hzero S L π Q Z hl hπ hf)).elim
    · exact (ground_not_self β (hγβ β hlt)).elim
  have hlim (i : M) (his : isSuccessor i β) : False := by
    have hiB := (his i).mpr (.inr rfl)
    rcases (his γ).mp hγm with hs'|rfl
    · exact hbad (hstep i β ((hβo.member hiB).1 γ hs') his hβκ
        (ih i hiB ((hβo.member hiB).1 γ hs')) S L π Q Z hl hπ hf)
    · exact hbad (hstep γ β (fun _ e => e) his hβκ (ih γ hiB (fun _ e => e))
        S L π Q Z hl hπ hf)
  have hno : ¬ groundCountableBounds w β := by
    intro hcb
    obtain ⟨S',L',c,hS',hL',_,ho'⟩ := h.1.order hs.alphabet hβκ hβo.1
    obtain ⟨rfl,rfl⟩ := hl.unique ⟨hS',hL'⟩
    exact hbad (hf.history_laver_of_full_masters hs h.1 hl ho' hγl hπ hβκ hβo hγm hcb
      (h.layer_master_supply hs hm hβκ hβo hl) ih)
  have hb : belongs β κ := by
    rcases ground_ordinal_compare hβo hκ with hlt|rfl|hlt
    · exact hlt
    · exact (hno (fun A hA hAw => hs.second.bound_subset hs.size
        (hAw.weaken (hs.first.cardinal.1.1 w (hs.first.above hs.omega.ordinal))) hA)).elim
    · exact (ground_not_self κ (hβκ κ hlt)).elim
  unfold groundCountableBounds at hno
  push Not at hno
  exact ⟨β,hb,hγm,hlim,hno,⟨S,L,π,Q,Z,hl,hπ,hf,hbad⟩,ih⟩

end Michael.Internal
