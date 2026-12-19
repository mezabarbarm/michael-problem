module

public import Michael.Model.GroundMichaelAssembly

/-! # The eventual interval inequality of Lemma 5.2 -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.Article
universe u

/-- In the stage system used in the certificate, the first compact
cuts are enough. Values are ordinals, so non-inclusion of the value
of x in the value of a means strict inequality x(k) > a(k). -/
theorem lemma_5_2 {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
    {S B w K κ R a : M} (h₁ : groundFirstCompactCuts S B w κ)
    (hw : omegaSet w) (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hS : groundSmallStages S B K κ) (hs : groundStageCover S B κ)
    (hm : groundIncreasingStages S) (hR : groundRankData R B w κ)
    (ha : groundMonPlus w a) :
    ∃ i, belongs i κ ∧ ∃ q, groundBairePlus w q ∧
    ∀ x, belongs x B → groundUltraMono x → ∀ β, graphAt R x β → isSubset i β →
    ∃ N, belongs N w ∧ ∀ n, belongs n w → isSubset N n → ∀ j, graphAt q n j →
    ∃ k y z, isSubset n k ∧ isSubset k j ∧ graphAt x k y ∧ graphAt a k z ∧ ¬isSubset y z := by
  obtain ⟨i,hi,q,hq,h⟩ := h₁.delay hw hκ hk hS hs hm hR ha
  refine ⟨i,hi,q,hq,?_⟩
  intro x hx hmono β hr hb
  by_contra he
  have hgap : groundGap w x a q := by
    intro N hN
    by_contra hn
    refine he ⟨N,hN,?_⟩
    intro n hnw hNn j hnj
    by_contra bad
    refine hn ⟨n,j,hNn,hnj,hq.1.value hnw hnj,?_⟩
    intro k y z hnk hkj hy hz
    by_contra hne
    exact bad ⟨k,y,z,hnk,hkj,hy,hz,hne⟩
  exact ground_not_self β (hb β (h x hx hmono hgap β hr))

end Michael.Internal.Article
