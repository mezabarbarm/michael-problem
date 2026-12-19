module

public import Michael.Model.GroundMichaelAssemblyFirst
public import Michael.Model.GroundMichaelCertificateReduction
public import Michael.Forcing.GroundMichaelPositive

/-! # Remaining obligations after the first compact construction

The two obligations below concern the countably cofinal tail and the
compact furnished by the ultrafilter component. No first-component
compact assertion or positive consistency assertion is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t T C w κ : M} {G : Set M}

def groundSecondPrefixCompactCuts (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (T C w κ : M) (B : hg.Extension ho.preorder) : Prop :=
  let u := hg.embed ho w
  groundHitsOldCuts w κ fun δ => ∃ Q Z q π, ∃ hf : groundPrefixStage P R T C w δ Q Z q π,
    let tr := GroundRealTrace (hg.project ho.preorder hf.proj) hf.order hg ho w
    ∃ D, isSubset D B ∧ baireCompact D B u ∧
      (∀ y, belongs y D → groundUltraMono y) ∧
      (∀ y, belongs y D → ∃ a, (∃ z, tr z a) ∧ groundMonPlus u a ∧
        ∀ f, (∃ z, tr z f) → groundBairePlus u f → groundGap u y a f) ∧
      (∀ x, (∃ z, tr z x) → ∃ y, belongs y D ∧ groundEventuallyLE x y u)

def groundSecondCompactScheme (T C w κ P R t : M) (ho : forcingOrder P R t) : Prop :=
  ∀ G (hg : GroundGeneric P R G),
    (∀ γ, belongs γ κ → ∀ A B c π,
      ∀ hf : groundPrefixStage P R T C w γ A B c π,
        (hg.project ho.preorder hf.proj).hasFactorLaver hf.order π P R w) →
    ∀ B : hg.Extension ho.preorder, baireSpace B (hg.embed ho w) →
      groundSecondPrefixCompactCuts hg ho T C w κ B

variable [Countable M] {W K I : M}

theorem groundSumIteration.compactScheme_of_second
    (h : groundSumIteration w K κ C T P R t)
    (hs : groundIndexSystem w W K κ I C)
    (hsecond : groundSecondCompactScheme T C w κ P R t h.2.2.2.2.2) :
    groundCompactScheme T C w κ P R t h.2.2.2.2.2 := by
  intro G hg hl B hB
  refine ⟨?_, hsecond G hg hl B hB⟩
  intro a ha F hF
  obtain ⟨δ,hδ,hcof,hcl,Q,Z,q,π,hf,d,hd,D,hDB,hD,hslow,hins⟩ :=
    h.first_compact_cuts hs hg h.2.2.2.2.2 hl hB a ha F hF
  exact ⟨δ,hδ,hcof,hcl,Q,Z,q,π,hf,d,D,hd,hDB,hD,hslow,hins⟩

theorem groundExtension_of_ch_tail_and_second
    (hCH : M ⊨ zfcCH)
    (hbridge : ∀ w W K κ I C T P R t : M,
      ∀ hs : groundIndexSystem w W K κ I C,
      ∀ h : groundSumIteration w K κ C T P R t,
        groundTailLimitScheme T C w κ ∧
        groundSecondCompactScheme T C w κ P R t h.2.2.2.2.2) :
    groundExtension M := by
  apply groundExtension_of_ch_tail_and_compacts hCH
  intro w W K κ I C T P R t hs h
  obtain ⟨hl,hsecond⟩ := hbridge w W K κ I C T P R t hs h
  exact ⟨hl,h.compactScheme_of_second hs hsecond⟩

theorem michael_relative_satisfiability_of_tail_and_second
    (hbase : zfcCH.IsSatisfiable)
    (hbridge : ∀ (M : Type) [language.Structure M] [M ⊨ ZFC.theory] [Countable M],
      ∀ w W K κ I C T P R t : M,
      ∀ hs : groundIndexSystem w W K κ I C,
      ∀ h : groundSumIteration w K κ C T P R t,
        groundTailLimitScheme T C w κ ∧
        groundSecondCompactScheme T C w κ P R t h.2.2.2.2.2) :
    (insert noMichaelF.not ZFC.theory).IsSatisfiable ∧
      (insert noMichaelF ZFC.theory).IsSatisfiable := by
  apply michael_relative_satisfiability_of_negative hbase
  intro M _ _ hCH
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp hCH).1
  exact groundExtension_of_ch_tail_and_second hCH (hbridge M)

end Michael.Internal
