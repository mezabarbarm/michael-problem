module

public import Michael.Ultra.GroundLowerCovers
public import Michael.Ultra.GroundSelectors

/-!
# Simultaneous decisions of the color fibers

The pairs of coordinates and possible digits form an internal countable
set. One binary partition per pair suffices. After this recursion the
family of rules is still countable and satisfies the invariant.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w A C H R E c o i a k : M}

def groundCellDecision (c o i a C : M) : Prop :=
  ∃ r S, belongs r C ∧ pairCode r S o ∧
    ((∀ e, belongs e S → groundSequenceDigit c e i a) ∨
     (∀ e, belongs e S → ¬groundSequenceDigit c e i a))

def groundCellDecisionF (c o i a C : Fin n) : Code n :=
  let l := fun x : Fin n => x.castSucc.castSucc
  let d := groundSequenceDigitF (l c).castSucc (Fin.last (n+2)) (l i).castSucc (l a).castSucc
  let b := belongsF (Fin.last (n+2)) (Fin.last (n+1)).castSucc
  exQ (exQ (belongsF (Fin.last n).castSucc (l C) ⊓
    (pairCodeF (Fin.last n).castSucc (Fin.last (n+1)) (l o) ⊓
      (allQ (impQ b d) ⊔ allQ (impQ b (notQ d))))))

theorem realize_groundCellDecision (c o i a C : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundCellDecisionF c o i a C).Realize e z ↔
      groundCellDecision (z c) (z o) (z i) (z a) (z C) := by
  simp only [groundCellDecisionF,groundCellDecision,allQ,impQ,exQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,BoundedFormula.realize_sup,BoundedFormula.realize_not,
    realize_pairCode,realize_belongs,realize_groundSequenceDigit,Fin.snoc_last,Fin.snoc_castSucc]

def groundCellGoal (c o E k C : M) : Prop :=
  ∀ p i a, graphAt E p k → pairCode p i a → groundCellDecision c o i a C

def groundCellGoalF : Code 5 :=
  allQ (allQ (allQ (impQ (graphAtF 2 5 3) (impQ (pairCodeF 5 6 7)
    (groundCellDecisionF 0 1 6 7 4)))))

theorem realize_groundCellGoal (c o E k C : M) :
    groundUltraGoal groundCellGoalF ![c,o,E] k C ↔ groundCellGoal c o E k C := by
  simp only [groundUltraGoal,groundCellGoalF,groundCellGoal,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_pairCode,realize_graphAt,
    realize_groundCellDecision]
  rfl

variable [M ⊨ ZFC.theory]

theorem groundUltraGood.decide_digit (h : groundUltraGood Ω w H A C)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (ho : isEmptySet o)
    (hh : ∀ S, isSubset S Ω → ∀ r, pairCode r S o → belongs r H)
    (hc : embeds C w) (c i a : M) :
    ∃ B, isSubset C B ∧ groundUltraGood Ω w H A B ∧ embeds B w ∧ groundCellDecision c o i a B := by
  obtain ⟨b,hb,hu⟩ := h.2.2.uniform hw hΩ hc
  obtain ⟨S,hS⟩ := ground_separate Ω (groundSequenceDigitF 0 3 1 2) ![c,i,a]
  obtain ⟨D,hD⟩ := ground_separate Ω (notQ (groundSequenceDigitF 0 3 1 2)) ![c,i,a]
  simp only [notQ,BoundedFormula.realize_not,realize_groundSequenceDigit] at hD
  simp only [realize_groundSequenceDigit] at hS
  have part : ∀ e, belongs e Ω → belongs e S ∨ belongs e D := by
    intro e he
    by_cases h : groundSequenceDigit c e i a
    · exact .inl ((hS e).mpr ⟨he,h⟩)
    · exact .inr ((hD e).mpr ⟨he,h⟩)
  obtain ⟨T,ht,ht',hp⟩ : ∃ T, isSubset T Ω ∧
      ((∀ e, belongs e T → groundSequenceDigit c e i a) ∨
       (∀ e, belongs e T → ¬groundSequenceDigit c e i a)) ∧ groundRulePossible Ω w C b T o := by
    rcases hu.partition hw hΩ hb.1 ho part with h|h
    · exact ⟨S,fun e he => ((hS e).mp he).1,.inl (fun e he => ((hS e).mp he).2),h⟩
    · exact ⟨D,fun e he => ((hD e).mp he).1,.inr (fun e he => ((hD e).mp he).2),h⟩
  obtain ⟨f,r,hf,_,hr,hadd⟩ := hp
  have hcode := (hr.resolve_right (fun h => h.1 ho)).2
  obtain ⟨X,hX⟩ := doubleton_exists r r
  obtain ⟨B,hB⟩ := ground_union₂ C X
  have h' (x : M) := (hB x).trans (or_congr Iff.rfl (singleton_iff.mpr hX x))
  have hsub : isSubset C B := fun x hx => (h' x).mpr (.inl hx)
  refine ⟨B,hsub,⟨fun x hx => hsub x (h.1 x hx),?_,(hadd.adjoin h').invariant hf⟩,
    hw.indexSize.adjoin hc (fun _ => (h' _).mp),r,T,(h' r).mpr (.inr rfl),hcode,ht'⟩
  intro x hx
  rcases (h' x).mp hx with hx|rfl
  · exact h.2.1 x hx
  · exact hh T ht _ hcode

theorem groundUltraInvariant.decisions (ha : groundUltraInvariant Ω w A)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hc : embeds A w)
    (ho : isEmptySet o) (c : M) :
    ∃ C, isSubset A C ∧ embeds C w ∧ groundUltraInvariant Ω w C ∧
      ∀ i a, belongs i w → belongs a w → groundCellDecision c o i a C := by
  obtain ⟨Q,hQ⟩ := ground_powerset Ω
  obtain ⟨D,hD⟩ := doubleton_exists o o
  obtain ⟨Y,hY⟩ := ground_pair_bound Q D
  obtain ⟨H,hH⟩ := ground_union₂ A Y
  have hh (S : M) (hS : isSubset S Ω) (r : M) (hr : pairCode r S o) : belongs r H :=
    (hH r).mpr (.inr (hY S ((hQ S).mpr hS) o ((hD o).mpr (.inr rfl)) r hr))
  obtain ⟨P,hP,_⟩ := ground_product w w
  obtain ⟨E,hE⟩ := embeds_pairs_omega hw (fun p hp => (hP p).mp hp)
  have good : groundUltraGood Ω w H A A := ⟨fun _ => id,fun x hx => (hH x).mpr (.inl hx),ha⟩
  obtain ⟨C,hC,hcw,hall⟩ := ground_ultra_recursion hw hΩ good hc hw.ordinal
    (fun k hk => embeds.subset (hw.transitive k hk)) groundCellGoalF ![c,o,E] (by
      intro k _ F hF hcnt
      simp only [realize_groundCellGoal]
      by_cases h : ∃ p i a, graphAt E p k ∧ pairCode p i a
      · obtain ⟨p,i,a,hp,hpa⟩ := h
        obtain ⟨B,hsub,hb,hbc,hdec⟩ := hF.decide_digit hw hΩ ho hh hcnt c i a
        refine ⟨B,hsub,hb,hbc,?_⟩
        intro q j b hq hqb
        obtain rfl := hE.2 _ _ _ ⟨hp,hq⟩
        obtain ⟨rfl,rfl⟩ := hpa.inj hqb
        exact hdec
      · exact ⟨F,fun _ => id,hF,hcnt,fun p i a hp hpa => (h ⟨p,i,a,hp,hpa⟩).elim⟩)
  refine ⟨C,hC.1,hcw (embeds.refl w),hC.2.2,fun i a hi ha => ?_⟩
  obtain ⟨p,hp⟩ := pairCode_exists i a
  obtain ⟨k,hk,hpk,_⟩ := hE.1.2 p ((hP p).mpr ⟨i,hi,a,ha,hp⟩)
  obtain ⟨B,hbc,hb⟩ := hall k hk
  obtain ⟨r,S,hr,hr'⟩ := (realize_groundCellGoal c o E k B).mp hb p i a hpk hp
  exact ⟨r,S,hbc r hr,hr'⟩

end Michael.Internal
