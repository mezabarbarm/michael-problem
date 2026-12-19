module

public import Michael.Forcing.GroundRelativeLaverPredensityStep
public import Michael.Model.GroundSumRelativeLaverCofinality

/-!
# From tagged decisions to absolute Laver for the whole iteration

The local input at each row is exactly the row part of
`groundRowPossible.advance`: a choice below a decision, not
necessarily a member of the decision table. Neither an initial
condition test nor a dense-set schedule for the limit is required.
The local choices must form one internal chain, not separate chains
for different row indices. This is not a tail preservation theorem.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K U γ S L I F A p Q W B H f : M}

/-- Every value read from the designated relation extends a decision
in the chosen list. No closure under strengthening of Q is used. -/
def groundLaverRowChoices (w L p B Q I A H : M) : Prop :=
  ∀ n, belongs n w → ∃ i V D, belongs i I ∧ graphAt A i V ∧ graphAt H n D ∧
    ∀ a x, graphAt V a x → ∃ z, belongs z D ∧ groundRowBelow L p B Q n x z

theorem groundLaverLocalChain.thin_of_choices
    (h : groundLaverLocalChain T C w U γ S L I F A)
    (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ)
    (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L)
    (hp : belongs p S) (ht : groundDecisionTable L p w B Q)
    (hsl : groundSlalom w f H) (hrows : groundLaverRowChoices w L p B Q I A H) :
    ∃ q, graphAt L q p ∧ groundThinRows L q w B Q f := by
  have ho := hm.order hγ hγκ hS
  have hstart : groundLaverLimitScheduled T S U I F A (fun x => graphAt L x p) := by
    obtain ⟨e,he,_⟩ := hm.omega.1.1
    obtain ⟨i,V,D,hi,hV,_,hv⟩ := hrows e he
    obtain ⟨u,hu,_⟩ := h.prefixes.entry hi
    refine ⟨i,u,hi,hu,?_⟩
    rintro s x _ _ ⟨V',a,hV',_,hx⟩ _
    obtain rfl := h.threads.single hV' hV
    obtain ⟨_,_,t,hxt,htv⟩ := hv a x hx
    exact ho.2.2 _ _ _ hxt htv.1
  have htests : ∀ n, belongs n w → groundLaverLimitScheduled T S U I F A (fun x =>
      ∀ r y, groundDecision L p B Q n r y → groundCompatible L r x →
        ∀ D, graphAt H n D → belongs y D) := by
    intro n hn
    obtain ⟨i,V,D,hi,hV,hD,hv⟩ := hrows n hn
    obtain ⟨u,hu,_⟩ := h.prefixes.entry hi
    refine ⟨i,u,hi,hu,?_⟩
    rintro s x _ _ ⟨V',a,hV',_,hx⟩ _ r y hy hc E hE
    obtain rfl := h.threads.single hV' hV
    obtain rfl := hsl.1.single hE hD
    obtain ⟨z,hz,hxz⟩ := hv a x hx
    exact (hxz.compatible ho (ht n hn) hy hc).symm ▸ hz
  obtain ⟨q,hq,_,hq'⟩ := h.slalom hm hγ hγκ hS hp hstart hsl htests
  exact ⟨q,hq,hq'⟩

/-- An absolute counterexample would yield a row schedule that fails on
a proper countable-cofinality limit, all of whose shorter stages are
Laver. The input concerns only those limits and finite-valued tables. -/
theorem groundSumIteration.laver_of_local_choices [Countable M] {P R t J : M}
    (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ J C) (hm : groundMasterSupply P R w)
    (hc : ∀ γ S L, belongs γ κ → isSubset w γ → (∀ i, ¬isSuccessor i γ) →
      (∃ X, isSubset X γ ∧ embeds X w ∧ ∀ b, belongs b γ → ¬isSubset X b) →
      groundLayer T C w γ S L →
      (∀ i, belongs i γ → ∀ Q Z, groundLayer T C w i Q Z → groundLaver Q Z w) →
      ∀ p, belongs p S → ∀ B Q, groundDecisionTable L p w B Q → groundFiniteRows L p w B Q →
      ∀ f, groundWidth w f → ∃ U I F A H, groundMasterSystem T C w κ K U ∧
        groundLaverLocalChain T C w U γ S L I F A ∧ groundSlalom w f H ∧
        groundLaverRowChoices w L p B Q I A H) :
    groundLaver P R w := by
  by_contra hn
  obtain ⟨γ,S,L,hγ,hw,hlim,hcof,hS,hbad,ih⟩ :=
    h.first_laver_failure_countable hs hm hn
  apply hbad
  intro p hp B Q ht hf f hwf
  obtain ⟨U,I,F,A,H,hm',hchain,hsl,hrows⟩ :=
    hc γ S L hγ hw hlim hcof hS ih p hp B Q ht hf f hwf
  exact hchain.thin_of_choices hm' (hs.second.cardinal.1.member hγ)
    (hs.second.cardinal.1.1 γ hγ) hS hp ht hsl hrows

end Michael.Internal
