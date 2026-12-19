module

public import Michael.Forcing.GroundQuotientSupport
public import Michael.Forcing.GroundCountableSupportCut
public import Michael.Forcing.GroundFactor
public import Michael.Forcing.GroundRelativeLaverCut
public import Michael.Forcing.GroundTailFactorCovering
public import Michael.Forcing.GroundNestedPrefixes
public import Michael.Forcing.GroundProjectedMasters

/-! # An old cut bounds countable families of quotient conditions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R b S L π δ C w : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

/-- Countable boundedness is preserved by a prefix with countable
masters. This uses the internal ω of the prefix and the extension. -/
theorem GroundGeneric.countable_bounds_of_master
    (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
    (hw : omegaSet w) (hm : groundMasterSupply P R w)
    (hc : groundCountableBounds w δ) :
    groundCountableBounds (hg.embed ho w) (hg.embed ho δ) := by
  intro A hA hAw
  obtain ⟨D,hD,hDw,hAD⟩ := hg.countable_ground_envelope ho hw hm hA hAw
  obtain ⟨β,hβ,hDb⟩ := hc D hD hDw
  exact ⟨hg.embed ho β,(hg.embed_mem ho β δ).mpr hβ,
    fun z hz => ((hg.embed_subset ho D β).mpr hDb) z (hAD z hz)⟩

/-- An old witness to unbounded countability also survives; no new
element can appear below an embedded ordinal. -/
theorem GroundGeneric.countable_bounds_iff_of_master
    (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
    (hw : omegaSet w) (hm : groundMasterSupply P R w) :
    groundCountableBounds (hg.embed ho w) (hg.embed ho δ) ↔
      groundCountableBounds w δ := by
  refine ⟨?_,hg.countable_bounds_of_master ho hw hm⟩
  intro h A hA hAw
  obtain ⟨j,hj,hAj⟩ := h (hg.embed ho A)
    ((hg.embed_subset ho A δ).mpr hA) (hg.embed_embeds ho hAw)
  obtain ⟨β,hβ,rfl⟩ := (hg.belongs_embed_iff ho j δ).mp hj
  exact ⟨β,hβ,(hg.embed_subset ho A β).mp hAj⟩

/-- The cut is chosen in the ground model even when the set of histories
was first assembled in the prefix extension. Each history keeps the same
old representative that witnesses its membership in the quotient. -/
theorem GroundFactor.countable_history_support_cut
    (h : GroundFactor hg ho π S L Q Z)
    (hh : groundHistories S δ C w) (hw : omegaSet w)
    (hm : groundMasterSupply P R w) (hc : groundCountableBounds w δ)
    {A : hg.Extension ho.preorder} (hA : isSubset A Q)
    (hAw : embeds A (hg.embed ho w)) :
    ∃ β, belongs β δ ∧ ∀ u, belongs u A →
      ∃ s p, belongs s S ∧ graphAt π s p ∧ p ∈ G ∧ u = hg.embed ho s ∧
        ∀ i, groundActive s i → belongs i β := by
  have hAS : isSubset A (hg.embed ho S) := by
    intro u hu
    obtain ⟨s,p,hsp,_,rfl⟩ := (h.carrier u).mp (hA u hu)
    exact (hg.embed_mem ho s S).mpr ((show functionOn π S from ⟨P,h.projection.graph⟩).domain hsp)
  obtain ⟨D,hDS,hDw,hAD⟩ := hg.countable_ground_envelope ho hw hm hAS hAw
  obtain ⟨β,hβ,hcut⟩ := hh.countable_support_cut hw hc hDS hDw
  refine ⟨β,hβ,fun u hu => ?_⟩
  obtain ⟨s,p,hsp,hp,rfl⟩ := (h.carrier u).mp (hA u hu)
  have hs := (show functionOn π S from ⟨P,h.projection.graph⟩).domain hsp
  exact ⟨s,p,hs,hsp,hp,rfl,hcut s ((hg.embed_mem ho s D).mp (hAD _ hu))⟩

/-- For the actual quotient, a first failure cannot be at an old
countably bounded cut, provided the shorter quotient charts are already
available and preserve the order below conditions supported by the cut. -/
theorem GroundFactor.laver_of_old_cuts
    (h : GroundFactor hg ho π S L Q Z)
    (hh : groundHistories S δ C w) (hw : omegaSet w)
    (hm : groundMasterSupply P R w) (hc : groundCountableBounds w δ)
    (hmq : groundMasterSupply Q Z (hg.embed ho w))
    (hδ : ordinalSet δ) {γ : M} (hγ : belongs γ δ)
    (hcharts : ∀ β, belongs β δ → isSubset γ β → ∃ Qβ Zβ σ,
      GroundProjection σ Q Z Qβ Zβ ∧ preorderOn Qβ Zβ ∧
      groundLaver Qβ Zβ (hg.embed ho w) ∧
      ∀ (d r a b' : hg.Extension ho.preorder) (s : M),
        d = hg.embed ho s → (∀ i, groundActive s i → belongs i β) →
        graphAt σ r a → graphAt σ d b' → graphAt Zβ a b' →
        graphAt Z r d) :
    groundLaver Q Z (hg.embed ho w) := by
  let _ := hg.zfc ho
  intro s hs B W ht hf f hwidth
  obtain ⟨q,U,hqs,hU,hUw,hd⟩ := hmq.predense_decisions h.preorder hs ht
  obtain ⟨β,hβ,hcut⟩ := h.countable_history_support_cut hh hw hm hc hU hUw
  obtain ⟨α,hα,hβα,hγα⟩ : ∃ α, belongs α δ ∧ isSubset β α ∧ isSubset γ α := by
    rcases ground_ordinal_compare (hδ.member hβ) (hδ.member hγ) with h | rfl | h
    · exact ⟨γ,hγ,(hδ.member hγ).1 β h,fun _ e => e⟩
    · exact ⟨β,hβ,fun _ e => e,fun _ e => e⟩
    · exact ⟨β,hβ,fun _ e => e,(hδ.member hβ).1 γ h⟩
  obtain ⟨Qβ,Zβ,σ,hσ,hβo,hβL,hback⟩ := hcharts α hα hγα
  obtain ⟨p,_,hqp,_⟩ := hσ.graph.2 q (h.preorder.2.1 _ _ hqs).1
  apply hσ.localize_laver h.preorder hβo ht hf hqs hqp hd _ hβL hwidth
  intro r d a b' hra hdb hdU hab
  obtain ⟨sr,_,_,_,_,hrfl,hsupp⟩ := hcut d hdU
  exact hback d r a b' sr hrfl (fun i hi => hβα i (hsupp i hi)) hra hdb hab

/-- High-cofinality localization for the actual relative tail of a
history iteration. The canonical restriction maps supply the charts. -/
theorem GroundFactor.history_laver_of_old_cuts
    {T κ K W I γ : M}
    (h : GroundFactor hg ho π S L Q Z)
    (hs : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hl : groundLayer T C w δ S L)
    (hγl : groundLayer T C w γ P R)
    (hπ : groundHistoryProjection π S P γ)
    (hδκ : isSubset δ κ) (hδ : ordinalSet δ) (hγ : belongs γ δ)
    (hm : groundMasterSupply P R w) (hc : groundCountableBounds w δ)
    (hmq : groundMasterSupply Q Z (hg.embed ho w))
    (ih : ∀ β, belongs β δ → isSubset γ β →
      ∀ (A B σ : M) (Q' Z' : hg.Extension ho.preorder),
        groundLayer T C w β A B → groundHistoryProjection σ A P γ →
        GroundFactor hg ho σ A B Q' Z' →
        groundLaver Q' Z' (hg.embed ho w)) :
    groundLaver Q Z (hg.embed ho w) := by
  apply h.laver_of_old_cuts hl.1 hs.omega hm hc hmq hδ hγ
  intro β hβ hγβ
  have hβδ := hδ.1 β hβ
  have hβκ : isSubset β κ := fun x hx => hδκ x (hβδ x hx)
  have hβo := (hδ.member hβ).1
  have hγo := (hδ.member hγ).1
  obtain ⟨A,B,c,hA,hB,hc',ho'⟩ := ht.order hs.alphabet hβκ hβo
  obtain ⟨τ,hτ,_⟩ := ground_history_projection hl.1 hA hβδ
  obtain ⟨σ,hσ,_⟩ := ground_history_projection hA hγl.1 hγβ
  have hτp := hτ.projection hs.omega hs.alphabet ht hδκ hβδ hβo hl.1 hA hl.2 hB
  have hσp := hσ.projection hs.omega hs.alphabet ht hβκ hγβ hγo hA hγl.1 hB hγl.2
  have hpf : groundPrefixStage S L T C w β A B c τ := by
    refine ⟨hA,hB,hc',ho',hτ,hτp,hτ.1,?_⟩
    intro a ha
    obtain ⟨p,⟨hp',ha',_,_⟩,_⟩ := ((hA _).mp ha).extend hs.omega hs.alphabet hδκ hβδ
    exact ⟨p,(hl.1 p).mpr hp',(hτ.at_iff hl.1 ((hl.1 p).mpr hp') a).mpr ha'⟩
  obtain ⟨Q',Z',hf⟩ := hσp.factor ho'.preorder hg ho
  obtain ⟨ρ,hr⟩ := hf.tail_history h hτp hl.1 hσ hπ hτ
  refine ⟨Q',Z',ρ,hr.projection,hf.preorder,ih β hβ hγβ A B σ Q' Z' ⟨hA,hB⟩ hσ hf,?_⟩
  intro d r a b' s hrs hfS hra hdb hab
  have hrQ := (hr.read _ _).mp hra
  obtain ⟨r',a',hra',rfl,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp hrQ.2
  obtain ⟨d',b'',hdb',eq,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp ((hr.read _ _).mp hdb).2
  have ed : d' = s := hg.embed_injective ho (eq.symm.trans hrs)
  subst d'
  rw [hrs]
  exact h.up hrQ.1 (hpf.below_supported_within ht hl.1 hl.2 hδκ hβo hra' hdb' hfS (hf.down hab))

/-- In an actual history quotient one does not need to assume properness
or master supply of the quotient separately: covering comes from the
full order. -/
theorem GroundFactor.history_laver_of_full_masters
    {T κ K W I γ c : M}
    (h : GroundFactor hg ho π S L Q Z)
    (hs : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hl : groundLayer T C w δ S L) (hfull : forcingOrder S L c)
    (hγl : groundLayer T C w γ P R)
    (hπ : groundHistoryProjection π S P γ)
    (hδκ : isSubset δ κ) (hδ : ordinalSet δ) (hγ : belongs γ δ)
    (hc : groundCountableBounds w δ)
    (hfullM : groundMasterSupply S L w)
    (ih : ∀ β, belongs β δ → isSubset γ β →
      ∀ (A B σ : M) (Q' Z' : hg.Extension ho.preorder),
        groundLayer T C w β A B → groundHistoryProjection σ A P γ →
        GroundFactor hg ho σ A B Q' Z' →
        groundLaver Q' Z' (hg.embed ho w)) :
    groundLaver Q Z (hg.embed ho w) := by
  have honto (p : M) (hp : belongs p P) : ∃ x, graphAt π x p := by
    obtain ⟨x,⟨hx,hr,_,_⟩,_⟩ :=
      ((hγl.1 _).mp hp).extend hs.omega hs.alphabet hδκ (hδ.1 γ hγ)
    exact ⟨x,(hπ.at_iff hl.1 ((hl.1 x).mpr hx) p).mpr hr⟩
  have hsury : surjectiveGraph π S P := by
    refine ⟨h.projection.graph,?_⟩
    intro p hp
    obtain ⟨s,he⟩ := honto p hp
    exact ⟨s,(show functionOn π S from ⟨P,h.projection.graph⟩).domain he,he⟩
  have hm := h.projection.masters hfull.preorder hsury hfullM
  exact h.history_laver_of_old_cuts hs ht hl hγl hπ hδκ hδ hγ hm hc
    (h.masters_of_full_covering hfull honto hs.omega hfullM) ih

end Michael.Internal
