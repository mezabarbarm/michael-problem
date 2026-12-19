module

public import Michael.Article.Cardinals
public import Michael.Model.GroundMichaelUniform

/-!
# Theorem 1.1, Proposition 5.3 and Corollary 5.4

Keep the very same witnesses P, R and t all the way to the final
membership sentence. The iteration is the sum iteration of the original
certificate. Nothing here identifies it with a stationary schedule.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.Article

universe u
variable {M : Type u} [language.Structure M]

/-- One forcing order, with its top t, forces the nonexistence of
Michael spaces, preserves all cardinals, and forces b = d = c = aleph two.
The first two clauses are exactly the original groundConclusion. -/
def Headline (M : Type u) [language.Structure M] : Prop :=
  ∃ P R t : M, forcingOrder P R t ∧ groundConclusion P R t ∧
    groundForces P R CardinalEqualitiesF t default

def extraF {n : ℕ} (P R t : Fin n) : Code n :=
  groundForcesF CardinalEqualitiesF P R t default

theorem realize_extra {n : ℕ} (P R t : Fin n) (e : Empty → M) (v : Fin n → M) :
    (extraF P R t).Realize e v ↔ groundForces (v P) (v R) CardinalEqualitiesF (v t) default := by
  have h0 : v ∘ (default : Fin 0 → Fin n) = (default : Fin 0 → M) :=
    funext fun i => Fin.elim0 i
  rw [extraF, realize_groundForces, h0]

def HeadlineF : language.Sentence :=
  exQ (exQ (exQ (forcingOrderF (0 : Fin 3) 1 2 ⊓
    (groundConclusionF 0 1 2 ⊓ extraF 0 1 2))))

theorem realize_headline (M : Type u) [language.Structure M] :
    (M ⊨ HeadlineF) ↔ Headline M := by
  change BoundedFormula.Realize HeadlineF (default : Empty → M) (default : Fin 0 → M) ↔ _
  let P := (Fin.last 0).castSucc.castSucc
  let R := (Fin.last 1).castSucc
  let t := Fin.last 2
  change (exQ (exQ (exQ (forcingOrderF P R t ⊓
    (groundConclusionF P R t ⊓ extraF P R t))))).Realize _ _ ↔ _
  simp only [Headline, P, R, t, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_forcingOrder, realize_groundConclusion, realize_extra, Fin.snoc_last, Fin.snoc_castSucc]

section Construction
variable [M ⊨ ZFC.theory] [Countable M] {w W K κ I C T P R t : M}

/-- Retain the rank principle before the original proof projects down
to noMichael. Both stationary compact conclusions come from this sum. -/
theorem forces_rank (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C) :
    groundForces P R groundRankPrincipleF t default := by
  let ho := h.2.2.2.2.2
  have hp := h.proper hs
  have hf := (groundForces_iff_generics ho.preorder ho.2.2.2.1 groundRankPrincipleF default).mpr
    (fun G hg _ => by
      let _ := hg.zfc ho
      rw [Unique.eq_default (hg.interpret ho.preorder ∘ (default : Fin 0 → GroundName P))]
      apply (realize_groundRankPrinciple _).mpr
      obtain ⟨B,hB,_⟩ := ground_functions (hg.embed ho w) (hg.embed ho w)
      obtain ⟨L,hl⟩ := h.1.labels h.2.1
      obtain ⟨S,hS⟩ := hl.real_stage_system hs h.1 h.2.2.1 h.2.2.2.1 ho hp hg (B := B) hB
      have cuts : prefixCompactCuts hg ho T C w κ B := by
        apply h.both_compact_cuts hs G hg _ B hB
        intro γ hγ A B' c π stage
        exact h.full_tail_laver hs (hp.masters hs.omega) (h.certified_tail_limits hs) hγ
          ⟨stage.histories,stage.relation⟩ stage.restrict (hg.project ho.preorder stage.proj)
          stage.order
      exact hS.rank_of_old_compacts h hs hp hB (cuts.reflect h hs hp hB hS))
  rw [Unique.eq_default (Subtype.val ∘ (default : Fin 0 → GroundName P))] at hf
  exact hf

omit [Countable M] in
theorem forces_equalities (ho : forcingOrder P R t)
    (hr : groundForces P R groundRankPrincipleF t default) :
    groundForces P R CardinalEqualitiesF t default := by
  have himp := ho.forces_of_models ho.2.2.2.1 (groundRankPrincipleF.imp CardinalEqualitiesF) (by
    intro N _ hz
    let : N ⊨ ZFC.theory := hz
    change (N ⊨ groundRankPrincipleF) → (N ⊨ CardinalEqualitiesF)
    intro h
    exact (realize_cardinalEqualities N).mpr
      (equalities_of_rank_principle ((realize_groundRankPrinciple N).mp h)))
  exact himp.2 t ho.2.2.2.1 (ho.1 t ho.2.2.2.1) hr

end Construction

theorem countable_headline [Countable M] (hCH : M ⊨ zfcCH) : Headline M := by
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp hCH).1
  obtain ⟨w,W,K,κ,I,C,T,P,R,t,hs,h⟩ := ground_ch_sum_iteration hCH
  have hr := forces_rank h hs
  exact ⟨P,R,t,h.2.2.2.2.2,h.conclusion_of_rank hs (h.proper hs) hr,
    forces_equalities h.2.2.2.2.2 hr⟩

/-- No external countability hypothesis remains. -/
theorem theorem_1_1 (M : Type u) [language.Structure M] (hz : M ⊨ zfcCH) : Headline M := by
  apply (realize_headline M).mp
  exact (zfcCH_valid_iff_countable HeadlineF).mpr
    (fun N _ _ h => (realize_headline N).mpr (countable_headline h)) M hz

theorem zfcCH_models_headline : zfcCH ⊨ᵇ HeadlineF := by
  apply _root_.FirstOrder.Language.Theory.models_sentence_iff.mpr
  intro M
  exact (realize_headline M).mpr (theorem_1_1 M M.is_model)

/-- Proposition 5.3 with the separation hypotheses visible. -/
theorem proposition_5_3 (hz : M ⊨ zfcCH) :
    ∃ w B X T : M, omegaSet w ∧ baireSpace B w ∧ topology X T ∧ groundRegularT1 X T ∧
      lindelof X T w ∧ ¬productLindelof X T B w :=
  regularMichael_of_CH hz

local notation "Derivable" => BooleanValued.SetTheory.Theory.Provable ZFC.theory

/-- Independence in both formulations. For the unrestricted case
the pair is expressed as existence and nonexistence. -/
theorem corollary_5_4 :
    (¬Derivable regularMichaelF ∧ ¬Derivable regularMichaelF.not) ∧
    (¬Derivable noMichaelF.not ∧ ¬Derivable noMichaelF) :=
  ⟨michael_hilbert_independence.1, michael_hilbert_independence.2.2,
    michael_hilbert_independence.2.1⟩

end Michael.Internal.Article
