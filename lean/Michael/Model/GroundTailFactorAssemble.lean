module

public import Michael.Model.GroundTailFactorProgram

/-!
# Reindexing a serial orbit and reading rows in an actual quotient

The time at which a row is processed and the cut reached at a time
need not be the same. Several rows may be handled at once. The
hypothesis on the states does not include a common lower bound, a
slalom, a prescribed sequence of conditions, or an external run.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Q Z γ δ w X N C A p B W f : M}

/-- A one-step invariant for the widths. Neither the list at a time nor
its decision values have to be fixed before the internal run. -/
def groundTailRows (Z w p B W f X N A : M) : Prop :=
  ∀ i, belongs i w → ∃ n, belongs n w ∧
    ∀ x r, belongs x X → graphAt N n x → graphAt A x r → graphAt Z r p ∧
      ∀ a, graphAt f i a → ∀ D, groundPossibilities Z r B W i D → embeds D a

theorem GroundTailProgram.assemble
    (h : GroundTailProgram Q Z w γ δ X N C A)
    (hw : omegaSet w) (hd : ordinalSet δ) (hz : preorderOn Q Z)
    (hist : ∀ r, belongs r Q → functionOn r δ)
    (hrow : groundTailRows Z w p B W f X N A) :
    ∃ J F, GroundTailFusion Q Z w γ δ J F ∧ groundTailScheduled Z w p B W f F := by
  obtain ⟨g,hg,live,moves⟩ := h.orbit hw hd hz
  have gon : functionOn g w := ⟨X,hg⟩
  have hc : functionOn C X := ⟨δ,h.cuts⟩
  have ha : functionOn A X := ⟨Q,h.conditions⟩
  have earlier {n m x y i k : M} (hn : graphAt g n x) (hm : graphAt g m y)
      (hi : graphAt C x i) (hk : graphAt C y k) (hnm : belongs n m) :
      belongs i k := by
    obtain ⟨r,hr,_⟩ := ha.entry (hc.domain hi)
    obtain ⟨s,hs,_⟩ := ha.entry (hc.domain hk)
    exact (moves _ _ _ _ _ _ _ _ hnm hn hm hi hr hk hs).1
  obtain ⟨J,hJ⟩ := ground_separate δ (exQ (exQ (graphAtF 0 3 4 ⊓ graphAtF 1 4 2))) ![g,C]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hJ
  change ∀ i, belongs i J ↔ belongs i δ ∧ ∃ n x, graphAt g n x ∧ graphAt C x i at hJ
  have mem {n x i : M} (hn : graphAt g n x) (hi : graphAt C x i) : belongs i J :=
    (hJ i).mpr ⟨h.cuts.value (hc.domain hi) hi,n,x,hn,hi⟩
  obtain ⟨D,hD,hD'⟩ := ground_uniformize J
    (exQ (graphAtF 0 3 4 ⊓ graphAtF 1 4 2)) ![g,C] (by
      intro i hi
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
      exact ((hJ i).mp hi).2)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hD'
  change ∀ i n, graphAt D i n → ∃ x, graphAt g n x ∧ graphAt C x i at hD'
  have small : embeds J w := by
    refine ⟨D,hD.bounded_by ?_,?_⟩
    · intro i n hn
      obtain ⟨x,hx,_⟩ := hD' i n hn
      exact gon.domain hx
    · rintro i k n ⟨hi,hk⟩
      obtain ⟨x,hx,hxi⟩ := hD' i n hi
      obtain ⟨y,hy,hyk⟩ := hD' k n hk
      obtain rfl := gon.single hx hy
      exact hc.single hxi hyk
  obtain ⟨F,hF,hF'⟩ := ground_uniformize J
    (exQ (exQ (graphAtF 0 5 6 ⊓ (graphAtF 1 6 3 ⊓ graphAtF 2 6 4)))) ![g,C,A] (by
      intro i hi
      obtain ⟨_,n,x,hn,hxi⟩ := (hJ i).mp hi
      obtain ⟨r,hr,_⟩ := ha.entry (hc.domain hxi)
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
      exact ⟨r,n,x,hn,hxi,hr⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hF'
  change ∀ i r, graphAt F i r → ∃ n x, graphAt g n x ∧ graphAt C x i ∧ graphAt A x r at hF'
  have hFQ : functionGraph F J Q := by
    apply hF.bounded_by
    intro i r hr
    obtain ⟨_,_,_,_,hxr⟩ := hF' _ _ hr
    exact h.conditions.value (ha.domain hxr) hxr
  have move {i k r s : M} (hr : graphAt F i r) (hs : graphAt F k s)
      (hik : belongs i k) : groundTailMove Z γ i r k s := by
    obtain ⟨n,x,hn,hxi,hxr⟩ := hF' i r hr
    obtain ⟨m,y,hm,hyk,hys⟩ := hF' k s hs
    rcases ground_ordinal_compare (hw.member_ordinal (gon.domain hn))
      (hw.member_ordinal (gon.domain hm)) with hnm|rfl|hmn
    · exact moves _ _ _ _ _ _ _ _ hnm hn hm hxi hxr hyk hys
    · obtain rfl := gon.single hn hm
      exact (ground_not_self _ (hc.single hxi hyk ▸ hik)).elim
    · have hki := earlier hm hn hyk hxi hmn
      exact (ground_not_self i ((hd.member (h.cuts.value (hc.domain hxi) hxi)).1 _ hki _ hik)).elim
  refine ⟨J,F,⟨small,fun i hi => ((hJ i).mp hi).1,?_,?_,hFQ,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨_,n,x,hn,hxi⟩ := (hJ i).mp hi
    exact h.base n x i (gon.domain hn) (hc.domain hxi) (live n x hn) hxi
  · intro d
    constructor
    · intro hδ
      obtain ⟨n,hn,hco⟩ := h.cofinal d hδ
      obtain ⟨x,hx,hnx,_⟩ := hg.2 n hn
      obtain ⟨i,hi,_⟩ := hc.entry hx
      exact ⟨i,mem hnx hi,hco x i hx (live n x hnx) hi⟩
    · rintro ⟨i,hi,hdi⟩
      exact hd.1 _ ((hJ i).mp hi).1 _ hdi
  · exact fun _ _ _ _ hr hs hik => (move hr hs hik).2.1
  · intro i k r s hr hs hik j a b hji hjγ hra hsb
    exact (hist s (hFQ.value (hF.domain hs) hs)).single
      ((move hr hs hik).2.2 j a hji hjγ hra) hsb
  · intro i hi
    obtain ⟨n,hn,hs⟩ := hrow i hi
    obtain ⟨x,hx,hnx,_⟩ := hg.2 n hn
    obtain ⟨k,hk,_⟩ := hc.entry hx
    obtain ⟨r,hr,_⟩ := hF.entry (mem hnx hk)
    obtain ⟨m,y,hm,hyk,hyr⟩ := hF' k r hr
    rcases ground_ordinal_compare (hw.member_ordinal hn)
      (hw.member_ordinal (gon.domain hm)) with hnm|rfl|hmn
    · exact (ground_not_self k (earlier hnx hm hk hyk hnm)).elim
    · obtain rfl := gon.single hnx hm
      exact ⟨k,r,hr,hs x r hx (live _ _ hnx) hyr⟩
    · exact (ground_not_self k (earlier hm hnx hyk hk hmn)).elim

variable [Countable M]
variable {P R : M}
variable {T C W₀ I κ K X Y t b γ : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}

/-- At the first countably cofinal candidate for failure it is enough
to give local serial moves and a width invariant in the actual quotient.
This is a reduction, not yet the construction of the invariant. -/
theorem groundSumIteration.factor_laver_of_tail_programs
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
          ∀ f, groundWidth (hg.embed ho w) f → ∃ D N J F,
            GroundTailProgram Q Z (hg.embed ho w) (hg.embed ho γ) (hg.embed ho β) D N J F ∧
            groundTailRows Z (hg.embed ho w) p B W f D N F) :
    ∀ β, isSubset β κ → ordinalSet β → isSubset γ β →
      ∀ S L π Q Z, groundLayer T C w β S L → groundHistoryProjection π S P γ →
        GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w) := by
  apply h.factor_laver_of_tail_fusions hs hm hγ hγl
  intro β hβ hγβ hlim hc ih S L π Q Z hl hπ k p hp B W ht hr f hf
  let _ := hg.zfc ho
  obtain ⟨D,N,J,F,prog,hrow⟩ := hschedule β hβ hγβ hlim hc ih S L π Q Z hl hπ k p hp B W ht hr f hf
  apply prog.assemble (hg.embed_omega ho hs.omega)
    ((hg.embed_ordinal ho _).mpr (hs.second.cardinal.1.member hβ)) k.preorder _ hrow
  intro r hr
  obtain ⟨s,_,_,_,rfl⟩ := (k.carrier r).mp hr
  exact (hg.embed_history ho (k.history_of_member hl hr)).1.1

end Michael.Internal
