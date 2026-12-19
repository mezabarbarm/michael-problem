module

public import Michael.Model.GroundSumRelativeLaverLimit
public import Michael.Forcing.GroundRelativeLaverCut
public import Michael.Forcing.GroundCountableSupportCut

/-!
# First failure is restricted to an internal limit of countable cofinality

At a limit bounding all internal countable subsets, simultaneous master
decisions are supported below one proper cut. The projection theorem
transfers absolute Laver from that cut. This includes the final length κ.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {S L T C κ K w W I H Z t j : M}

theorem groundLayer.laver_of_countable_bounds (hl : groundLayer T C w j S L)
    (hs : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hj : isSubset j κ) (hjo : ordinalSet j) (hc : groundCountableBounds w j)
    (hm : groundMasterSupply S L w)
    (ih : ∀ i, belongs i j → ∀ P R, groundLayer T C w i P R → groundLaver P R w) :
    groundLaver S L w := by
  obtain ⟨S',L',c,hS',hL',_,ho⟩ := ht.order hs.alphabet hj hjo.1
  obtain ⟨rfl,rfl⟩ := hl.unique ⟨hS',hL'⟩
  intro s hsS B V hV hfin f hf
  obtain ⟨q,U,hq,hUS,hU,hd⟩ := hm.predense_decisions ho.preorder hsS hV
  obtain ⟨i,hi,hsupp⟩ := hl.1.countable_support_cut hs.omega hc hUS hU
  have hij := hjo.1 i hi
  have hit := (hjo.member hi).1
  obtain ⟨P,R,b,hP,hR,hb,hpr⟩ := ht.order hs.alphabet (fun x hx => hj x (hij x hx)) hit
  obtain ⟨π,hπ,_⟩ := ground_history_projection hl.1 hP hij
  have hp := hπ.projection hs.omega hs.alphabet ht hj hij hit hl.1 hP hl.2 hR
  have hprefix : groundPrefixStage S L T C w i P R b π := by
    refine ⟨hP,hR,hb,hpr,hπ,hp,hπ.1,?_⟩
    intro a ha
    obtain ⟨p,⟨hp',ha',_,_⟩,_⟩ := ((hP _).mp ha).extend hs.omega hs.alphabet hj hij
    have hpS := (hl.1 p).mpr hp'
    exact ⟨p,hpS,(hπ.at_iff hl.1 hpS a).mpr ha'⟩
  obtain ⟨p,_,hqp,_⟩ := hp.graph.2 q (ho.2.1 _ _ hq).1
  exact hp.localize_laver ho.preorder hpr.preorder hV hfin hq hqp hd
    (fun _ d _ _ hra hdb hdu => hprefix.below_supported_within ht hl.1 hl.2 hj hit
      hra hdb (hsupp d hdu)) (ih i hi P R ⟨hP,hR⟩) hf

theorem groundSumIteration.laver_of_prefixes (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply H Z w)
    (ih : ∀ i, belongs i κ → ∀ P R, groundLayer T C w i P R → groundLaver P R w) :
    groundLaver H Z w := by
  have hc : groundCountableBounds w κ := fun _ hA ha =>
    hs.second.bound_subset hs.size
      (ha.weaken (hs.first.cardinal.1.1 w (hs.first.above hs.omega.ordinal))) hA
  exact groundLayer.laver_of_countable_bounds ⟨h.2.2.1,h.2.2.2.1⟩ hs h.1
    (fun _ e => e) hs.second.cardinal.1 hc hm ih

variable [Countable M]

/-- A failure would already occur at a proper limit stage, witnessed
to have countable cofinality by a set A of the internal model. -/
theorem groundSumIteration.first_laver_failure_countable (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply H Z w)
    (hn : ¬groundLaver H Z w) :
    ∃ j S L, belongs j κ ∧ isSubset w j ∧ (∀ i, ¬isSuccessor i j) ∧
      (∃ A, isSubset A j ∧ embeds A w ∧ ∀ b, belongs b j → ¬isSubset A b) ∧
      groundLayer T C w j S L ∧ ¬groundLaver S L w ∧
        ∀ i, belongs i j → ∀ P R, groundLayer T C w i P R → groundLaver P R w := by
  obtain ⟨j,S,L,hj,hjo,hwj,hlim,hl,hbad,ih⟩ := h.first_laver_failure hs hm hn
  have hjκ : belongs j κ := by
    rcases ground_ordinal_compare hjo hs.second.cardinal.1 with e|e|e
    · exact e
    · subst j
      exact (hn (h.laver_of_prefixes hs hm ih)).elim
    · exact (ground_not_self κ (hj κ e)).elim
  obtain ⟨S',L',c,J,hstage⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hjκ
  obtain ⟨rfl,rfl⟩ := hl.unique ⟨hstage.histories,hstage.relation⟩
  have hno : ¬groundCountableBounds w j := fun hc =>
    hbad (hl.laver_of_countable_bounds hs h.1 hj hjo hc
      (hstage.proj.masters h.2.2.2.2.2.preorder hstage.onto hm) ih)
  unfold groundCountableBounds at hno
  push Not at hno
  exact ⟨j,S,L,hjκ,hwj,hlim,hno,hl,hbad,ih⟩

end Michael.Internal
