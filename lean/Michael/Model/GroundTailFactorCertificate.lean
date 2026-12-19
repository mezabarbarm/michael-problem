module

public import Michael.Model.GroundTailFactorAssemble
public import Michael.Model.GroundMichaelRemaining

/-!
# The serial tail obligation of the relative consistency certificate

The first hypothesis in the final theorem below quantifies only over
legal states and one-step extensions of these states. In particular,
it does not ask for a conclusion about countable-limit quotients. The
second hypothesis concerns the compactum for the ultrafilter iterand.
Both still require proofs to obtain the full certificate.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable [Countable M] {T C w W₀ I κ K P R t : M}

/-- The one-step obligation is imposed only if Laver is already true
on every shorter tail over the same generic. -/
def groundTailProgramScheme (T C w κ : M) : Prop :=
  ∀ γ, belongs γ κ → ∀ A B c, groundLayer T C w γ A B →
    ∀ (G : Set M) (hg : GroundGeneric A B G) (ho : forcingOrder A B c) β,
      belongs β κ → belongs γ β → (∀ i, ¬isSuccessor i β) →
      (∃ E, isSubset E β ∧ embeds E w ∧ ∀ i, belongs i β → ¬isSubset E i) →
      (∀ i, belongs i β → isSubset γ i →
        ∀ S L π Q Z, groundLayer T C w i S L → groundHistoryProjection π S A γ →
          GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w)) →
      ∀ S L π Q Z, groundLayer T C w β S L → groundHistoryProjection π S A γ →
        GroundFactor hg ho π S L Q Z →
        ∀ p, belongs p Q → ∀ D W, groundDecisionTable Z p (hg.embed ho w) D W →
          groundFiniteRows Z p (hg.embed ho w) D W →
          ∀ f, groundWidth (hg.embed ho w) f → ∃ X N J F,
            GroundTailProgram Q Z (hg.embed ho w) (hg.embed ho γ) (hg.embed ho β) X N J F ∧
            groundTailRows Z (hg.embed ho w) p D W f X N F

theorem groundSumIteration.tail_limit_of_programs
    (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hp : groundTailProgramScheme T C w κ) :
    groundTailLimitScheme T C w κ := by
  intro γ hγ A B c hγl G hg ho β hβ hγβ _ _ _
  have hκ := hs.second.cardinal.1
  exact h.factor_laver_of_tail_programs hs ((h.proper hs).masters hs.omega) hγ hγl
    (hp γ hγ A B c hγl G hg ho)
    β (hκ.1 _ hβ) (hκ.member hβ) ((hκ.member hβ).1 _ hγβ)

theorem groundExtension_of_ch_programs_and_second
    (hCH : M ⊨ zfcCH)
    (hbridge : ∀ w W K κ I C T P R t : M,
      ∀ _hs : groundIndexSystem w W K κ I C,
      ∀ h : groundSumIteration w K κ C T P R t,
        groundTailProgramScheme T C w κ ∧
        groundSecondCompactScheme T C w κ P R t h.2.2.2.2.2) :
    groundExtension M := by
  apply groundExtension_of_ch_tail_and_second hCH
  intro w W K κ I C T P R t hs h
  obtain ⟨hp,hsecond⟩ := hbridge w W K κ I C T P R t hs h
  exact ⟨h.tail_limit_of_programs hs hp,hsecond⟩

theorem michael_relative_satisfiability_of_programs_and_second
    (hbase : zfcCH.IsSatisfiable)
    (hbridge : ∀ (M : Type) [language.Structure M] [M ⊨ ZFC.theory] [Countable M],
      ∀ w W K κ I C T P R t : M,
      ∀ _hs : groundIndexSystem w W K κ I C,
      ∀ h : groundSumIteration w K κ C T P R t,
        groundTailProgramScheme T C w κ ∧
        groundSecondCompactScheme T C w κ P R t h.2.2.2.2.2) :
    (insert noMichaelF.not ZFC.theory).IsSatisfiable ∧
      (insert noMichaelF ZFC.theory).IsSatisfiable := by
  apply michael_relative_satisfiability_of_negative hbase
  intro M _ _ hCH
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp hCH).1
  exact groundExtension_of_ch_programs_and_second hCH (hbridge M)

end Michael.Internal
