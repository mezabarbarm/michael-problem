module

public import Michael.Model.GroundDiagramProgram
public import Michael.Model.GroundFirstEndpoint

/-!
# Simultaneous induction on right endpoints using quotient programs

At a countably cofinal endpoint, the induction hypothesis includes
intervals with all possible earlier base points. A program is only
required in each actual generic extension and for the particular
decision table and width at hand.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {T C w W₀ I κ K X Y t β γ P R b S L π : M}

theorem groundSumIteration.factor_thin_of_program
    (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hβ : belongs β κ) (hγ : belongs γ β)
    (hP : groundLayer T C w γ P R) (hS : groundLayer T C w β S L)
    (hπ : groundHistoryProjection π S P γ)
    {ho : forcingOrder P R b} {G : Set M} {hg : GroundGeneric P R G}
    {Q Z : hg.Extension ho.preorder} (k : GroundFactor hg ho π S L Q Z)
    {p B W f D N J F : hg.Extension ho.preorder} (ht : groundDecisionTable Z p (hg.embed ho w) B W)
    (prog : GroundTailProgram Q Z (hg.embed ho w) (hg.embed ho γ) (hg.embed ho β) D N J F)
    (hrow : groundTailRows Z (hg.embed ho w) p B W f D N F) :
    ∃ q, graphAt Z q p ∧ groundThinRows Z q (hg.embed ho w) B W f := by
  let _ := hg.zfc ho
  have hκ := hs.second.cardinal.1
  have hβo := hκ.member hβ
  have hγo := hβo.member hγ
  have hw := hg.embed_omega ho hs.omega
  have hist : ∀ r, belongs r Q → functionOn r (hg.embed ho β) := by
    intro r hr
    obtain ⟨s,_,_,_,rfl⟩ := (k.carrier r).mp hr
    exact (hg.embed_history ho (k.history_of_member hS hr)).1.1
  obtain ⟨U,V,hfus,hrows⟩ := prog.assemble hw ((hg.embed_ordinal ho _).mpr hβo) k.preorder hist hrow
  have hm := (h.proper hs).masters hs.omega
  have hm' := h.layer_master_supply hs hm (hκ.1 γ (hκ.1 _ hβ _ hγ)) hγo hP
  obtain ⟨q,hq,he⟩ := h.tail_fusion hs hP hγo hβo (hβo.1 _ hγ)
    (hκ.1 _ hβ) hS hπ k hm' hfus
  exact hrows.thin k.preorder hw ht hq he

theorem groundSumIteration.all_intervals_of_joint_programs
    (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hp : ∀ β, belongs β κ → groundJointLimit w β → groundAllIntervals T C w β →
      ∀ γ, belongs γ β → ∀ P R b S L π,
      groundLayer T C w γ P R → groundLayer T C w β S L → groundHistoryProjection π S P γ →
      ∀ (ho : forcingOrder P R b) G (hg : GroundGeneric P R G) Q Z,
        GroundFactor hg ho π S L Q Z →
        ∀ p, belongs p Q → ∀ B W, groundDecisionTable Z p (hg.embed ho w) B W →
          groundFiniteRows Z p (hg.embed ho w) B W →
          ∀ f, groundWidth (hg.embed ho w) f → ∃ D N J F,
            GroundTailProgram Q Z (hg.embed ho w) (hg.embed ho γ) (hg.embed ho β) D N J F ∧
            groundTailRows Z (hg.embed ho w) p B W f D N F) :
    groundAllIntervals T C w κ := by
  apply h.all_intervals_of_joint_limits hs
  intro β hβ hj ih γ hγ P R b S L π hP hS hπ ho G hg Q Z k p hq B W ht hr f hf
  obtain ⟨D,N,J,F,prog,hrow⟩ := hp β hβ hj ih γ hγ P R b S L π hP hS hπ ho G hg Q Z k
    p hq B W ht hr f hf
  exact h.factor_thin_of_program hs hβ hγ hP hS hπ k ht prog hrow

end Michael.Internal
