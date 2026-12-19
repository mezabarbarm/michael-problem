module

public import Michael.Forcing.GroundHistoryOrder

/-!
# Definable recursion of comparison tables

The step needs to produce a unique lawful table only for earlier lawful
tables. A guarded formula returns the empty set on malformed inputs.
Internal Foundation then shows that there is no first bad coordinate.
The resulting sequence satisfies the original step at every coordinate.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {T U κ K C w i t p q : M}

theorem groundHistoryLE.congr (h : ∀ j, belongs j i → ∀ s, graphAt U j s ↔ graphAt T j s) :
    groundHistoryLE U i p q ↔ groundHistoryLE T i p q := by
  constructor
  · intro hle j hj a x y ha hx hy
    obtain ⟨s,hs,hcmp⟩ := hle j hj a x y ha hx hy
    exact ⟨s,(h j hj s).mp hs,hcmp⟩
  · intro hle j hj a x y ha hx hy
    obtain ⟨s,hs,hcmp⟩ := hle j hj a x y ha hx hy
    exact ⟨s,(h j hj s).mpr hs,hcmp⟩

theorem groundTableLaws.congr (h : ∀ j, belongs j i → ∀ s, graphAt U j s ↔ graphAt T j s) :
    groundTableLaws t U i C w ↔ groundTableLaws t T i C w := by
  simp only [groundTableLaws,groundHistoryLE.congr h]

private def guardedStepF (φ : Code (n+3)) : Code (n+2+3) :=
  let C := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let w := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let i := (Fin.last (n+2)).castSucc.castSucc
  let U := (Fin.last (n+3)).castSucc
  let t := Fin.last (n+4)
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc
  let step := groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b i) U) t)
  let ok := groundRulesF U i C w
  (ok ⊓ (step ⊓ groundTableLawsF t U i C w)) ⊔ (notQ ok ⊓ isEmptySetF t)

private theorem realize_guardedStep (φ : Code (n+3)) (v : Fin n → M) (C w i U t : M) :
    groundStep (guardedStepF φ) (Fin.snoc (Fin.snoc v C) w) i U t ↔
      (groundRules U i C w ∧ groundStep φ v i U t ∧ groundTableLaws t U i C w) ∨
      (¬ groundRules U i C w ∧ isEmptySet t) := by
  simp only [groundStep, guardedStepF, notQ, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_groundRules,
    realize_groundReindex, realize_groundTableLaws, realize_isEmptySet, Fin.comp_snoc,
    Fin.snoc_last, Fin.snoc_castSucc]
  simp only [Function.comp_def, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundRules.restrict (hT : groundRules T κ C w)
    (hU : groundRestriction U T i) (hi : transitiveSet i) : groundRules U i C w := by
  refine ⟨hU.1,?_⟩
  intro j s hs
  have hji := hU.1.domain hs
  exact (groundTableLaws.congr (fun k hk => hU.at_iff hT.1 (hi j hji k hk))).mpr
    (hT.2 j s (hs.mono hU.2))

variable {φ : Code (n+3)} {v : Fin n → M}

/-- A minimal counterexample in the internal set of failed table laws
would have an admissible input, forcing the lawful branch of the guard. -/
private theorem guarded_rules (hκ : ordinalSet κ) (hT : functionOn T κ)
    (he : recursiveEntries (guardedStepF φ) (Fin.snoc (Fin.snoc v C) w) T) :
    groundRules T κ C w := by
  obtain ⟨D,hD⟩ := ground_separate κ
    (exQ (graphAtF 0 3 4 ⊓ notQ (groundTableLawsF 4 0 3 1 2))) ![T,C,w]
  have hd (j : M) : belongs j D ↔ belongs j κ ∧
      ∃ s, graphAt T j s ∧ ¬ groundTableLaws s T j C w := by
    simp only [hD, exQ, notQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_graphAt, realize_groundTableLaws]
    rfl
  refine ⟨hT,?_⟩
  intro j s hs
  by_contra hn
  obtain ⟨i,hi,hmin⟩ := ground_minimal
    (show ∃ i, belongs i D from ⟨j,(hd j).mpr ⟨hT.domain hs,s,hs,hn⟩⟩)
  obtain ⟨hiκ,t,ht,hbad⟩ := (hd i).mp hi
  obtain ⟨U,hU,hUT,hg⟩ := he i t ht
  have hu : groundRestriction U T i := ⟨hU,hUT⟩
  have hpre : groundRules U i C w := by
    refine ⟨hU,?_⟩
    intro k y hy
    have hk := hU.domain hy
    apply (groundTableLaws.congr (fun l hl => hu.at_iff hT (hκ.2 i hiκ k hk l hl))).mpr
    by_contra hf
    exact hmin k hk ((hd k).mpr ⟨hκ.1 i hiκ k hk,y,hy.mono hUT,hf⟩)
  rcases (realize_guardedStep _ _ _ _ _ _ _).mp hg with ⟨_,_,hl⟩ | ⟨h,_⟩
  · exact hbad ((groundTableLaws.congr (fun _ hk => hu.at_iff hT hk)).mp hl)
  · exact h hpre

theorem ground_rule_recursion (κ C w : M) (hκ : ordinalSet κ)
    (φ : Code (n+3)) (v : Fin n → M)
    (hstep : ∀ i, belongs i κ → ∀ U, groundRules U i C w →
      ∃! t, groundStep φ v i U t ∧ groundTableLaws t U i C w) :
    ∃! T, groundRules T κ C w ∧ recursiveEntries φ v T := by
  obtain ⟨T,⟨hT,he⟩,hu⟩ := ground_ordinal_recursion κ hκ (guardedStepF φ)
    (Fin.snoc (Fin.snoc v C) w) (fun i hi U _ => by
      simp only [realize_guardedStep]
      by_cases h : groundRules U i C w
      · simp only [h,true_and,not_true_eq_false,false_and,or_false]
        exact hstep i hi U h
      · simp only [h,false_and,not_false_eq_true,true_and,false_or]
        obtain ⟨_,⟨e,_,h⟩,_⟩ := ground_inductive M
        exact ⟨e,h,fun _ h' => h'.unique h⟩)
  have hr := guarded_rules hκ hT he
  refine ⟨T,⟨hr,?_⟩,?_⟩
  · intro i t ht
    obtain ⟨U,hU,hUT,h⟩ := he i t ht
    have hpre := hr.restrict (show groundRestriction U T i from ⟨hU,hUT⟩)
      (hκ.2 i (hT.domain ht))
    rcases (realize_guardedStep _ _ _ _ _ _ _).mp h with ⟨_,hs,_⟩ | ⟨hn,_⟩
    · exact ⟨U,hU,hUT,hs⟩
    · exact (hn hpre).elim
  · rintro F ⟨hf,he'⟩
    refine hu F ⟨hf.1,?_⟩
    intro i t ht
    obtain ⟨U,hU,hUF,h⟩ := he' i t ht
    have hres : groundRestriction U F i := ⟨hU,hUF⟩
    have hpre := hf.restrict hres (hκ.2 i (hf.1.domain ht))
    refine ⟨U,hU,hUF,(realize_guardedStep _ _ _ _ _ _ _).mpr (.inl ⟨hpre,h,?_⟩)⟩
    exact (groundTableLaws.congr (fun _ hk => hres.at_iff hf.1 hk)).mpr (hf.2 i t ht)

/-- Build the iteration on a specified ordinal. The instruction is an
internal formula. It suffices to prove its step property when the earlier
history order, explicitly supplied here, is a forcing order. -/
theorem ground_iteration (hκ : ordinalSet κ) (hC : groundAlphabet κ K C) (w : M)
    (φ : Code (n+3)) (v : Fin n → M)
    (hstep : ∀ i, belongs i κ → ∀ U, functionOn U i → ∀ P R b,
      groundHistories P i C w → groundHistoryOrder R P U i → groundBlank b i →
      forcingOrder P R b → ∃! t, groundStep φ v i U t ∧ groundTableLaws t U i C w) :
    ∃ T H R b, groundRules T κ C w ∧ recursiveEntries φ v T ∧
      groundHistories H κ C w ∧ groundHistoryOrder R H T κ ∧ groundBlank b κ ∧
      forcingOrder H R b := by
  have hs (i : M) (hi : belongs i κ) (U : M) (hu : groundRules U i C w) :
      ∃! t, groundStep φ v i U t ∧ groundTableLaws t U i C w := by
    obtain ⟨P,hP,_⟩ := hC.histories (hκ.1 i hi) w
    obtain ⟨R,hR,_⟩ := ground_history_order P U i
    obtain ⟨b,hb,_⟩ := ground_blank i
    exact hstep i hi U hu.1 P R b hP hR hb
      (hu.prefixOrder hC (hκ.1 i hi) (hκ.2 i hi) hP hR hb)
  obtain ⟨T,⟨hT,he⟩,_⟩ := ground_rule_recursion κ C w hκ φ v hs
  obtain ⟨H,R,b,hH,hR,hb,ho⟩ := hT.order hC (fun _ hx => hx) hκ.1
  exact ⟨T,H,R,b,hT,he,hH,hR,hb,ho⟩

end Michael.Internal
