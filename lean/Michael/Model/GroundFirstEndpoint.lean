module

public import Michael.Model.GroundAllIntervals
public import Michael.Model.GroundSumLocalPrefixes
public import Michael.Model.GroundTailFactorCertificate

/-!
# Endpoint induction simultaneously over every base generic

At the only remaining limit step for the Laver property, the induction
hypothesis applies to every strict subinterval with earlier right
endpoint. This matters when choosing ground names for auxiliary cut
pairs before seeing their generics. In addition, the whole
old layer at the current endpoint
is already Laver, even before the target quotient is handled.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {T C w W I κ K H Y t β : M}

/-- Limits for which the top endpoint can still fail. -/
def groundJointLimit (w β : M) : Prop :=
  isSubset w β ∧ (∀ i, ¬ isSuccessor i β) ∧
    ∃ A, isSubset A β ∧ embeds A w ∧ ∀ b, belongs b β → ¬ isSubset A b

theorem groundSumIteration.all_intervals_of_joint_limits
    (h : groundSumIteration w K κ C T H Y t)
    (hs : groundIndexSystem w W K κ I C)
    (hl : ∀ j, belongs j κ → groundJointLimit w j →
      groundAllIntervals T C w j → groundIntervalsAt T C w j) :
    groundAllIntervals T C w κ := by
  by_contra hn
  obtain ⟨β,hβ,hn',ih⟩ := groundAllIntervals.first_failure hs h.1 hn
  have hκ := hs.second.cardinal.1
  have hβo := hκ.member hβ
  have hβκ := hκ.1 _ hβ
  have hm := (h.proper hs).masters hs.omega
  apply hn'
  intro γ hγ P R b S L π hp hS hπ ho G hg Q Z hf
  have hγo := hβo.member hγ
  have ih' := ih.fixed hβo hγ hp hg ho
  by_cases hlim : ∀ i, ¬ isSuccessor i β
  · by_cases hc : groundCountableBounds w β
    · obtain ⟨S',L',c,hS',hL',_,ho'⟩ := h.1.order hs.alphabet hβκ hβo.1
      obtain ⟨rfl,rfl⟩ := hS.unique ⟨hS',hL'⟩
      exact hf.history_laver_of_full_masters hs h.1 hS ho' hp hπ hβκ hβo hγ hc
        (h.layer_master_supply hs hm hβκ hβo hS) ih'
    · have hwβ : isSubset w β := by
        rcases ground_ordinal_compare hs.omega.ordinal hβo with hw|rfl|hw
        · exact hβo.1 w hw
        · exact fun _ e => e
        · rcases hs.omega.zero_or_successor hw with he|⟨i,_,hi⟩
          · exact (he _ hγ).elim
          · exact (hlim _ hi).elim
      unfold groundCountableBounds at hc
      push Not at hc
      exact hl β hβ ⟨hwβ,hlim,hc⟩ ih γ hγ P R b S L π hp hS hπ ho G hg Q Z hf
  · push Not at hlim
    obtain ⟨i,hi⟩ := hlim
    have hiβ := (hi i).mpr (.inr rfl)
    have hγi : isSubset γ i := by
      rcases (hi γ).mp hγ with e|rfl
      · exact (hβo.member hiβ).1 _ e
      · exact fun _ e => e
    exact h.factor_laver_step hs hm (hβκ _ hiβ) hi hγo hγi hp hS hπ hf (ih' i hiβ hγi)

omit [Countable M] in
theorem groundAllIntervals.tail_limits (h : groundAllIntervals T C w κ) :
    groundTailLimitScheme T C w κ :=
  fun γ _ P R b hp G hg ho β hβ hγ _ _ _ S L π Q Z hS hπ =>
    h β hβ γ hγ P R b S L π hp hS hπ ho G hg Q Z

/-- The same-endpoint *absolute* assertion costs no quotient assumption
at that endpoint. -/
theorem groundSumIteration.laver_through_endpoint
    (h : groundSumIteration w K κ C T H Y t)
    (hs : groundIndexSystem w W K κ I C) (hβ : belongs β κ)
    (hprev : groundAllIntervals T C w β) :
    ∀ j, isSubset j β → ordinalSet j →
      ∀ S L, groundLayer T C w j S L → groundLaver S L w := by
  intro j hj hjo S L hS
  by_contra hn
  obtain ⟨D,hD⟩ := ground_successor β
  let φ : Code 4 := exQ (exQ (groundLayerF 0 1 2 3 4 5 ⊓ notQ (groundLaverF 4 5 2)))
  obtain ⟨A,ha⟩ := ground_separate D φ ![T,C,w]
  have hA (i : M) : belongs i A ↔ belongs i D ∧
      ∃ P R, groundLayer T C w i P R ∧ ¬groundLaver P R w := by
    simp only [ha,φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_not,realize_groundLayer,realize_groundLaver]
    rfl
  have hκ := hs.second.cardinal.1
  have hβo := hκ.member hβ
  have hjD : belongs j D := by
    apply (hD _).mpr
    rcases ground_ordinal_compare hjo hβo with e|rfl|e
    · exact .inl e
    · exact .inr rfl
    · exact (ground_not_self β (hj β e)).elim
  obtain ⟨i,hi,hmin⟩ := ground_minimal (show ∃ i, belongs i A from
    ⟨j,(hA j).mpr ⟨hjD,S,L,hS,hn⟩⟩)
  obtain ⟨hiD,P,R,hP,hbad⟩ := (hA i).mp hi
  have hio := (hD.ordinal hβo).member hiD
  have hiβ : isSubset i β := by
    rcases (hD i).mp hiD with e|rfl
    · exact hβo.1 i e
    · exact fun _ e => e
  have hiκ : belongs i κ := by
    rcases (hD i).mp hiD with e|rfl
    · exact hκ.1 _ hβ _ e
    · exact hβ
  have ih (l : M) (hl : belongs l i) (U V : M) (hp : groundLayer T C w l U V) :
      groundLaver U V w :=
    by_contra fun e => hmin l hl ((hA l).mpr ⟨(hD l).mpr (.inl (hiβ l hl)),U,V,hp,e⟩)
  have hm := (h.proper hs).masters hs.omega
  have hwi : isSubset w i := by
    rcases ground_ordinal_compare hs.omega.ordinal hio with e|rfl|e
    · exact hio.1 w e
    · exact fun _ e => e
    · exact (hbad (h.finite_laver hs hm e hP)).elim
  have hlim (l : M) (hl : isSuccessor l i) : False := by
    have hli := (hl _).mpr (.inr rfl)
    exact hbad (h.laver_layer_step hs hm (hκ.1 _ hiκ _ hli) hl hiκ (ih l hli) hP)
  have hno : ¬groundCountableBounds w i := fun hc =>
    hbad (hP.laver_of_countable_bounds hs h.1 (hκ.1 _ hiκ) hio hc
      (h.layer_master_supply hs hm (hκ.1 _ hiκ) hio hP) ih)
  unfold groundCountableBounds at hno
  push Not at hno
  obtain ⟨J,hj',hpos,hinc,hco⟩ := ground_countable_limit_clock hs.omega hio hwi hlim hno
  obtain ⟨D',V,A',ha'⟩ := ground_history_parameters hs.alphabet hκ w
  have had := h.prefix_advances hs ha' (hκ.1 _ hiκ)
  have prev : groundAllIntervals T C w i := fun l hl => hprev l (hiβ l hl)
  exact hbad (h.laver_at_clock hs hiκ hwi hP hj' hpos hinc hco ha' had prev.prefixes ih)

/-- In particular, an absolute counterexample must be strictly preceded
by a failure at *some* genuine interval. -/
theorem groundSumIteration.earlier_interval_of_bad_layer
    (h : groundSumIteration w K κ C T H Y t)
    (hs : groundIndexSystem w W K κ I C) (hβ : belongs β κ)
    {S L : M} (hl : groundLayer T C w β S L) (hn : ¬groundLaver S L w) :
    ∃ j, belongs j β ∧ ¬groundIntervalsAt T C w j := by
  by_contra hnone
  push Not at hnone
  exact hn (h.laver_through_endpoint hs hβ hnone β (fun _ e => e)
    (hs.second.cardinal.1.member hβ) S L hl)

end Michael.Internal
