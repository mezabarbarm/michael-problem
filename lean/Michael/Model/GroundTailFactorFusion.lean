module

public import Michael.Model.GroundTailFactorFrozen

/-!
# Fusion in the actual quotient, including countable cofinality

A single old active lower bound, modulo separative equivalence, exists
for every internally countable cofinal descending family whose initial
tail letters stabilize at the indicated cuts.  The entries of the
family can have different initial conditions in the prefix generic.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

variable {T C γ δ w κ K X Y t W₀ I : M}
variable {J F : hg.Extension ho.preorder}

theorem GroundFactor.history_of_member (k : GroundFactor hg ho π S L Q Z)
    (hl : groundLayer T C w δ S L) {r : M} (hr : belongs (hg.embed ho r) Q) :
    groundHistory r δ C w := by
  obtain ⟨a,_,hra⟩ := k.active.mp hr
  exact (hl.1 _).mp ((show functionOn π S from ⟨P,k.projection.graph⟩).domain hra)

variable [Countable M]

/-- No descending chain of base conditions is chosen. The witness q is
an old condition, whereas the entire chain F is allowed to be new. -/
theorem groundSumIteration.tail_fusion (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hγl : groundLayer T C w γ P R) (hγ : ordinalSet γ)
    (hδ : ordinalSet δ) (hγδ : isSubset γ δ) (hδκ : isSubset δ κ)
    (hl : groundLayer T C w δ S L) (hπ : groundHistoryProjection π S P γ)
    (k : GroundFactor hg ho π S L Q Z) (hm : groundMasterSupply P R w)
    (H : GroundTailFusion Q Z (hg.embed ho w) (hg.embed ho γ) (hg.embed ho δ) J F) :
    ∃ q, belongs (hg.embed ho q) Q ∧
      ∀ i u, graphAt F i u → ∀ v, graphAt Z v (hg.embed ho q) → groundCompatible Z v u := by
  let _ := hg.zfc ho
  have hoδ := (hg.embed_ordinal ho _).mpr hδ
  obtain ⟨f,hf,hfixed⟩ := H.history (hg.embed_omega ho hs.omega) hoδ (C := hg.embed ho C) (by
    intro u hu
    obtain ⟨s,_,_,_,rfl⟩ := (k.carrier u).mp hu
    exact hg.embed_history ho (k.history_of_member hl hu))
  obtain ⟨q,c,hq,hcq,hc,hprefix⟩ :=
    h.realize_tail_prefixes hs hγl hγ hγδ hδκ hg ho hm hf
  have hqQ := k.active.mpr ⟨c,hc,(hπ.at_iff hl.1 ((hl.1 _).mpr hq) c).mpr hcq⟩
  refine ⟨q,hqQ,?_⟩
  intro i u hu
  have hF : functionOn F J := ⟨Q,H.sequence⟩
  have hi := hF.domain hu
  have huQ := H.sequence.value hi hu
  obtain ⟨p,_,_,_,rfl⟩ := (k.carrier u).mp huQ
  have hp := (hl.1 _).mpr (k.history_of_member hl huQ)
  apply h.below_of_tail_cuts hs hl hπ k hδ hδκ hp
  intro j hj
  obtain ⟨l,hlJ,hil,hjl⟩ := H.later hoδ (H.cuts _ hi) ((hg.embed_mem ho _ _).mpr hj)
  obtain ⟨β,hβ,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp (H.cuts _ hlJ)
  have hjβ := (hg.embed_mem ho _ _).mp hjl
  have hγβ := (hg.embed_subset ho _ _).mp (H.base _ hlJ)
  obtain ⟨v,hvQ,hv,_⟩ := H.sequence.2 _ hlJ
  obtain ⟨d,_,_,_,rfl⟩ := (k.carrier v).mp hvQ
  have hd := (hl.1 _).mpr (k.history_of_member hl hvQ)
  have hβδ := hδ.1 _ hβ
  have hβo := hδ.member hβ
  have hβκ : isSubset β κ := fun _ e => hδκ _ (hβδ _ e)
  obtain ⟨A,B,b',hA,hB,_,ho'⟩ := h.1.order hs.alphabet hβκ hβo.1
  have hβl : groundLayer T C w β A B := ⟨hA,hB⟩
  obtain ⟨τ,hτ,_⟩ := ground_history_projection hl.1 hA hβδ
  obtain ⟨ρ,hρ,_⟩ := ground_history_projection hA hγl.1 hγβ
  have proj := hτ.projection hs.omega hs.alphabet h.1 hδκ hβδ hβo.1 hl.1 hA hl.2 hB
  have proj' := hρ.projection hs.omega hs.alphabet h.1 hβκ hγβ hγ.1 hA hγl.1 hB hγl.2
  obtain ⟨U,V,k'⟩ := proj'.factor ho'.preorder hg ho
  obtain ⟨σ,hσ⟩ := k'.tail_history k proj hl.1 hρ hπ hτ
  obtain ⟨s,_,hps,_⟩ := hτ.1.2 _ hp
  obtain ⟨r,_,hdr,_⟩ := hτ.1.2 _ hd
  have hsσ := (hσ.read _ _).mpr ⟨huQ,(hg.embed_graph ho _ _ _).mpr hps⟩
  have hrσ := (hσ.read _ _).mpr ⟨hvQ,(hg.embed_graph ho _ _ _).mpr hdr⟩
  have hrs := hσ.projection.project_separative k.preorder hrσ hsσ (H.descent _ _ _ _ hu hv hil)
  have hrU := hσ.projection.graph.value hvQ hrσ
  obtain ⟨q',hq',_⟩ := hq.1.1.restrict hβδ
  have hqr := (hprefix β A B ρ hγβ hβδ hβl hρ U V k' q' hq').2 r hrU (by
    intro l x hlγ hx
    have hr := hτ.2 _ _ hdr
    exact hfixed _ _ hv _ _ ((hg.embed_mem ho _ _).mpr (hr.1.domain hx))
      (fun e => hlγ ((hg.embed_mem ho _ _).mp e)) ((hg.embed_graph ho _ _ _).mpr (hx.mono hr.2)))
  refine ⟨β,A,B,ρ,hβ,hjβ,hγβ,hβl,hρ,U,V,k',q',s,hq',hτ.2 _ _ hps,?_⟩
  intro x hx
  obtain ⟨y,hyx,hyr⟩ := hqr.1 x hx
  obtain ⟨z,hzy,hzs⟩ := hrs y hyr
  exact ⟨z,k'.preorder.2.2 _ _ _ hzy hyx,hzs⟩

end Michael.Internal
