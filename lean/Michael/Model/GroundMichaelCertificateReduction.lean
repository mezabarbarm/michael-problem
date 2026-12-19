module

public import Michael.Model.GroundQuotientLimitReduction
public import Michael.Model.GroundMichaelAssemblyLocal
public import Michael.Model.GroundMichaelAssemblyProper
public import Michael.Forcing.GroundRelativeConsistency

/-! # Remaining mathematical obligations for the concrete certificate -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {T C w W I κ K P R t : M}

/-- Induction hypotheses refer only to shorter quotients over the
same prefix generic. The critical case is internally countably cofinal. -/
def groundTailLimitScheme (T C w κ : M) : Prop :=
  ∀ γ, belongs γ κ → ∀ A B c, groundLayer T C w γ A B →
    ∀ (G : Set M) (hg : GroundGeneric A B G) (ho : forcingOrder A B c) β,
      belongs β κ → belongs γ β → (∀ i, ¬isSuccessor i β) →
      (∃ E, isSubset E β ∧ embeds E w ∧ ∀ i, belongs i β → ¬isSubset E i) →
      (∀ i, belongs i β → isSubset γ i →
        ∀ S L π Q Z, groundLayer T C w i S L → groundHistoryProjection π S A γ →
          GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w)) →
      ∀ S L π Q Z, groundLayer T C w β S L → groundHistoryProjection π S A γ →
        GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w)

theorem groundSumIteration.full_tail_laver
    (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply P R w)
    (hlim : groundTailLimitScheme T C w κ)
    {γ A B c π : M} (hγ : belongs γ κ) (hγl : groundLayer T C w γ A B)
    (hπ : groundHistoryProjection π P A γ)
    {G : Set M} (hg : GroundGeneric A B G) (ho : forcingOrder A B c) :
    hg.hasFactorLaver ho π P R w := by
  have hκ := hs.second.cardinal.1
  have hγo := hκ.member hγ
  have hγk := hκ.1 γ hγ
  have hP : groundLayer T C w κ P R := ⟨h.2.2.1,h.2.2.2.1⟩
  have hf := hπ.projection hs.omega hs.alphabet h.1 (fun _ e => e) hγk hγo.1 hP.1 hγl.1 hP.2 hγl.2
  obtain ⟨Q,Z,hQ⟩ := hf.factor h.2.2.2.2.2.preorder hg ho
  exact ⟨Q,Z,hQ,h.factor_laver_of_countable_limits hs hm hγ hγl
    (hlim γ hγ A B c hγl G hg ho)
    κ (fun _ e => e) hκ hγk P R π Q Z hP hπ hQ⟩

/-- The two stationary compact assertions are tested with Laver
already available in every genuine tail of the concrete ground sum. -/
def groundCompactScheme (T C w κ P R t : M) (ho : forcingOrder P R t) : Prop :=
  ∀ G (hg : GroundGeneric P R G),
    (∀ γ, belongs γ κ → ∀ A B c π,
      ∀ hf : groundPrefixStage P R T C w γ A B c π,
        (hg.project ho.preorder hf.proj).hasFactorLaver hf.order π P R w) →
    ∀ B : hg.Extension ho.preorder, baireSpace B (hg.embed ho w) →
      prefixCompactCuts hg ho T C w κ B

theorem groundSumIteration.extension_of_certificate_parts
    (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper P R w)
    (hlim : groundTailLimitScheme T C w κ)
    (hc : groundCompactScheme T C w κ P R t h.2.2.2.2.2) :
    groundExtension M := by
  let ho := h.2.2.2.2.2
  refine ⟨P,R,t,ho,h.conclusion_of_prefix_compacts hs hp ?_⟩
  intro G hg ho' B hB
  apply hc G hg _ B hB
  intro γ hγ A B' c π hf
  exact h.full_tail_laver hs (hp.masters hs.omega) hlim hγ
    ⟨hf.histories,hf.relation⟩ hf.restrict (hg.project ho.preorder hf.proj) hf.order

/-- Conditional completion for an arbitrary countable ground model of
ZFC+CH. No separate iteration-existence, cardinal-preservation,
properness or rank-reflection hypothesis remains here. -/
theorem groundExtension_of_ch_tail_and_compacts
    (hCH : M ⊨ zfcCH)
    (hbridge : ∀ w W K κ I C T P R t : M,
      ∀ hs : groundIndexSystem w W K κ I C,
      ∀ h : groundSumIteration w K κ C T P R t,
        groundTailLimitScheme T C w κ ∧
        groundCompactScheme T C w κ P R t h.2.2.2.2.2) :
    groundExtension M := by
  obtain ⟨w,W,K,κ,I,C,T,P,R,t,hs,h⟩ := ground_ch_sum_iteration hCH
  obtain ⟨hl,hc⟩ := hbridge w W K κ I C T P R t hs h
  exact h.extension_of_certificate_parts hs (h.proper hs) hl hc

end Michael.Internal
