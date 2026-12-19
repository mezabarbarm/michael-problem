module

public import Michael.Model.GroundTailFactorFusion
public import Michael.Model.GroundQuotientLimitReduction

/-!
# From internally scheduled tail fusions to the Laver certificate

There is no common slalom input. Each row only needs to have the
required width somewhere in the sequence. Its labels need not be
downward closed: the consistency and density clauses of the original
decision table suffice. The remaining input is the construction of
such a sequence at an internally countably cofinal limit.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R p q r D E i B W w F f J : M}

omit [M ⊨ ZFC.theory] in
/-- A separative comparison suffices for a row whose two conditions
are in the cone where the decision row is defined. -/
theorem groundPossibilities.separative_mono (ho : preorderOn P R)
    (hrow : groundDecisionRow R p B W i)
    (hqp : graphAt R q p) (hrp : graphAt R r p)
    (hle : ∀ u, graphAt R u q → groundCompatible R u r)
    (hd : groundPossibilities R q B W i D) (he : groundPossibilities R r B W i E) :
    isSubset D E := by
  intro y hy
  obtain ⟨u,huq,hyB,huy⟩ := (hd y).mp hy
  obtain ⟨v,hvu,hvr⟩ := hle u huq
  obtain ⟨l,z,hlv,hlz⟩ := hrow.2 v (ho.2.2 _ _ _ hvr hrp)
  have hyl := hrow.1 u y l z ⟨ho.2.2 _ _ _ huq hqp,hyB,huy⟩ hlz
    ⟨l,ho.2.2 _ _ _ hlv hvu,ho.1 _ (ho.2.1 _ _ hlv).1⟩
  obtain rfl := hyl
  exact (he _).mpr ⟨l,ho.2.2 _ _ _ hlv hvr,hlz.2⟩

/-- Each row is small at *some* cut, not necessarily a specified cut. -/
def groundTailScheduled (R w p B W f F : M) : Prop :=
  ∀ i, belongs i w → ∃ j r, graphAt F j r ∧ graphAt R r p ∧
    ∀ a, graphAt f i a → ∀ D, groundPossibilities R r B W i D → embeds D a

theorem groundTailScheduled.thin (h : groundTailScheduled R w p B W f F)
    (ho : preorderOn P R) (hw : omegaSet w) (ht : groundDecisionTable R p w B W)
    (hq : belongs q P)
    (hle : ∀ j r, graphAt F j r → ∀ u, graphAt R u q → groundCompatible R u r) :
    ∃ z, graphAt R z p ∧ groundThinRows R z w B W f := by
  obtain ⟨i,hi,_⟩ := hw.1.1
  obtain ⟨j,r,hr,hrp,_⟩ := h i hi
  obtain ⟨z,hzq,hzr⟩ := hle _ _ hr q (ho.1 _ hq)
  have hzp := ho.2.2 _ _ _ hzr hrp
  refine ⟨z,hzp,?_⟩
  intro l hl a ha D hd
  obtain ⟨k,s,hs,hsp,hs'⟩ := h l hl
  obtain ⟨E,he,_⟩ := ground_possibilities R s B W l
  have hsub := hd.separative_mono ho (ht l hl) hzp hsp
    (fun u hu => hle k s hs u (ho.2.2 _ _ _ hu hzq)) he
  exact (hs' a ha E he).of_subset hsub

variable [Countable M]
variable {T C W₀ I κ K X Y t b γ : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}

/-- All countable-limit inputs are internal sequences in the actual
prefix extension. No external fusion, lower bound, or slalom is an input. -/
theorem groundSumIteration.factor_laver_of_tail_fusions
    (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C) (hm : groundMasterSupply X Y w)
    (hγ : belongs γ κ) (hγl : groundLayer T C w γ P R)
    (hschedule : ∀ β, belongs β κ → belongs γ β → (∀ i, ¬isSuccessor i β) →
      (∃ A, isSubset A β ∧ embeds A w ∧ ∀ i, belongs i β → ¬isSubset A i) →
      (∀ i, belongs i β → isSubset γ i →
        ∀ S L π Q Z, groundLayer T C w i S L → groundHistoryProjection π S P γ →
          GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w)) →
      ∀ S L π Q Z, groundLayer T C w β S L → groundHistoryProjection π S P γ →
        GroundFactor hg ho π S L Q Z →
        ∀ p, belongs p Q → ∀ B W, groundDecisionTable Z p (hg.embed ho w) B W →
          groundFiniteRows Z p (hg.embed ho w) B W →
          ∀ f, groundWidth (hg.embed ho w) f → ∃ J F,
            GroundTailFusion Q Z (hg.embed ho w) (hg.embed ho γ) (hg.embed ho β) J F ∧
            groundTailScheduled Z (hg.embed ho w) p B W f F) :
    ∀ β, isSubset β κ → ordinalSet β → isSubset γ β →
      ∀ S L π Q Z, groundLayer T C w β S L → groundHistoryProjection π S P γ →
        GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w) := by
  apply h.factor_laver_of_countable_limits hs hm hγ hγl
  intro β hβ hγβ hlim hc ih S L π Q Z hl hπ k p hp B W ht hr f hf
  let _ := hg.zfc ho
  obtain ⟨J,F,hfus,hrow⟩ := hschedule β hβ hγβ hlim hc ih S L π Q Z hl hπ k p hp B W ht hr f hf
  have hκ := hs.second.cardinal.1
  have hγo := hκ.member hγ
  have hβo := hκ.member hβ
  have hm' := h.layer_master_supply hs hm (hκ.1 _ hγ) hγo hγl
  obtain ⟨q,hq,he⟩ := h.tail_fusion hs hγl hγo hβo (hβo.1 _ hγβ)
    (hκ.1 _ hβ) hl hπ k hm' hfus
  exact hrow.thin k.preorder (hg.embed_omega ho hs.omega) ht hq he

end Michael.Internal
