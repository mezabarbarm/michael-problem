module

public import Michael.Forcing.GroundDiagramChain
public import Michael.Forcing.GroundProperOps

/-!
# Closing countable sets under all tests for their own coordinates

The tests supplied by each condition form a countable set. One new
operation, besides those already witnessing properness, adds precisely
these tests. The resulting master works for the coordinate tests and
any prescribed countable family of additional dense sets.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R T C w B K κ I L i p D E : M}

def groundCoordinateTest (P L K p i D : M) : Prop :=
  ∀ d, belongs d D ↔ belongs d P ∧ ∃ k, belongs k K ∧ groundCoordinateDecision L i p d k

def groundCoordinateTestF (P L K p i D : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc
  let d := Fin.last n
  let k := Fin.last (n+1)
  allQ (iffQ (belongsF d D.castSucc) (belongsF d P.castSucc ⊓
    exQ (belongsF k (l K) ⊓ groundCoordinateDecisionF (l L) (l i) (l p) d.castSucc k)))

theorem realize_groundCoordinateTest (P L K p i D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCoordinateTestF P L K p i D).Realize a v ↔
      groundCoordinateTest (v P) (v L) (v K) (v p) (v i) (v D) := by
  simp only [groundCoordinateTestF,groundCoordinateTest,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_groundCoordinateDecision,
    Fin.snoc_castSucc,Fin.snoc_last]

def groundOwnTests (P L K p E : M) : Prop :=
  ∀ D, belongs D E ↔ ∃ i, groundActive p i ∧ groundCoordinateTest P L K p i D

def groundOwnTestsF (P L K p E : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc
  let D := Fin.last n
  let i := Fin.last (n+1)
  allQ (iffQ (belongsF D E.castSucc) (exQ (groundActiveF (l p) i ⊓
    groundCoordinateTestF (l P) (l L) (l K) (l p) i D.castSucc)))

theorem realize_groundOwnTests (P L K p E : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundOwnTestsF P L K p E).Realize a v ↔
      groundOwnTests (v P) (v L) (v K) (v p) (v E) := by
  simp only [groundOwnTestsF,groundOwnTests,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_groundActive,realize_groundCoordinateTest,
    Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem ground_coordinate_test (P L K p i : M) :
    ∃! D, groundCoordinateTest P L K p i D := by
  obtain ⟨D,hD⟩ := ground_separate P (exQ (belongsF 5 1 ⊓ groundCoordinateDecisionF 0 3 2 4 5))
    ![L,K,p,i]
  have hd : groundCoordinateTest P L K p i D := by
    intro d
    simp only [hD,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_groundCoordinateDecision]
    rfl
  exact ⟨D,hd,fun _ h => extensionality fun d => (h d).trans (hd d).symm⟩

theorem groundCoordinateTest.dense (h : groundCoordinateTest P L K p i D)
    (hs : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hl : groundLabeled T C K w κ L) (hp : belongs p P) (hi : groundActive p i) :
    groundDense P R D := by
  obtain ⟨x,hx,_⟩ := hi
  have hiκ := ((hh p).mp hp).1.1.domain hx
  obtain ⟨Q,S,b,F,hf⟩ := hs.prefixStage ht hh hr hiκ
  refine ⟨fun d hd => ((h d).mp hd).1,fun r hr => ?_⟩
  obtain ⟨d,hdr,hdec⟩ := hl.decision_dense ht hs.alphabet hh hf hiκ hp hr
  exact ⟨d,(h d).mpr ⟨(ho.2.1 _ _ hdr).1,hdec⟩,hdr⟩

theorem groundHistory.own_tests (h : groundHistory p κ C w) (P L K : M) :
    ∃ E, groundOwnTests P L K p E ∧ embeds E w := by
  obtain ⟨S,hS,hs⟩ := h.2
  obtain ⟨E,F,hF,he⟩ := ground_function S (groundCoordinateTestF 0 1 2 3 4 5)
    ![P,L,K,p] (by
      intro i _
      simp only [realize_groundCoordinateTest]
      exact ground_coordinate_test P L K p i)
  simp only [realize_groundCoordinateTest] at he
  refine ⟨E,fun D => ⟨?_,?_⟩,hF.reverse.trans hs⟩
  · intro hd
    obtain ⟨i,hi,hid⟩ := hF.2 _ hd
    exact ⟨i,((hS i).mp hi).2,(he i hi D).mp hid⟩
  · rintro ⟨i,hi,hd⟩
    have his := (hS i).mpr ⟨h.1.1.domain hi.choose_spec.1,hi⟩
    exact hF.1.value his ((he i his D).mpr hd)

/-- A countable set of conditions together with the required master.
The auxiliary family E will allow reading digits along with the labels. -/
theorem groundLabeled.hull (hl : groundLabeled T C K w κ L)
    (hs : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hproper : groundProper P R w) (hp : belongs p P)
    (he : embeds E w) (he' : groundDenseFamily P R E) :
    ∃ q U, graphAt R q p ∧ belongs p U ∧ isSubset U P ∧ embeds U w ∧ groundMaster R U E q ∧
      ∀ s, belongs s U → ∀ i, groundActive s i → ∀ r, graphAt R r q →
        ∃ d, belongs d U ∧ groundCompatible R r d ∧ ∃ k, belongs k K ∧
          groundCoordinateDecision L i s d k := by
  obtain ⟨A,F,hA,hF,hprop⟩ := hproper
  obtain ⟨W,hW,hW'⟩ := ground_uniformize P (groundOwnTestsF 0 1 2 4 5 ⊓ embedsF 5 3)
    ![P,L,K,w] (by
      intro s hs'
      simp only [BoundedFormula.realize_inf,realize_groundOwnTests,realize_embeds]
      exact ((hh s).mp hs').own_tests P L K)
  have test (s D) (hd : graphAt W s D) : groundOwnTests P L K s D ∧ embeds D w := by
    have h := hW' s D hd
    simp only [BoundedFormula.realize_inf,realize_groundOwnTests,realize_embeds] at h
    exact h
  obtain ⟨G,hG,hg⟩ := groundOpSmall.unary (A := A) hs.omega hW (by
    intro s H hH
    refine ⟨(test s H hH).2,fun D hd => ?_⟩
    obtain ⟨i,hi,hD⟩ := ((test s H hH).1 D).mp hd
    exact hA.2 _ (hD.dense hs ht hh hr ho hl (hW.domain hH) hi))
  obtain ⟨J,hJ,hj⟩ := hF.combine hs.omega hG
  obtain ⟨S,hS⟩ := doubleton_exists p p
  obtain ⟨X,hX⟩ := ground_union₂ E S
  have hx (x : M) : belongs x X ↔ belongs x E ∨ x = p :=
    (hX x).trans (or_congr_right (singleton_iff.mpr hS x))
  have hxa : isSubset X A := by
    intro x h
    rcases (hx x).mp h with h|rfl
    · exact hA.2 _ (he' _ h)
    exact hA.1 _ hp
  obtain ⟨V,hxv,hv,hv',hjv⟩ := hJ.close hs.omega hxa
    (hs.omega.indexSize.adjoin he (fun _ h => (hx _).mp h))
  have hpv := hxv p ((hx p).mpr (.inr rfl))
  obtain ⟨q,hq,hm⟩ := hprop V hv hv' (hj V hjv).1 p hp hpv
  obtain ⟨U,hU⟩ := ground_separate V (belongsF 1 0) ![P]
  have hu (s : M) : belongs s U ↔ belongs s V ∧ belongs s P := by
    simp only [hU,realize_belongs]
    rfl
  refine ⟨q,U,hq,(hu p).mpr ⟨hpv,hp⟩,fun s h => ((hu s).mp h).2,
    hv'.of_subset (fun s h => ((hu s).mp h).1),?_,?_⟩
  · intro D hd r hr'
    obtain ⟨d,hdv,hdd,hc⟩ := hm D (hxv _ ((hx D).mpr (.inl hd))) (he' D hd) r hr'
    exact ⟨d,(hu d).mpr ⟨hdv,(he' D hd).1 _ hdd⟩,hdd,hc⟩
  · intro s hsu i hi r hr'
    obtain ⟨hsv,hsp⟩ := (hu s).mp hsu
    obtain ⟨H,hH,_⟩ := hW.entry hsp
    obtain ⟨D,hd,_⟩ := ground_coordinate_test P L K s i
    have hDH := ((test s H hH).1 D).mpr ⟨i,hi,hd⟩
    have hdv := hg V hv (hj V hjv).2 s hsv H hH D hDH
    obtain ⟨d,hdv',hdd,hc⟩ := hm D hdv (hd.dense hs ht hh hr ho hl hsp hi) r hr'
    obtain ⟨hdp,hdec⟩ := (hd d).mp hdd
    exact ⟨d,(hu d).mpr ⟨hdv',hdp⟩,hc,hdec⟩

end Michael.Internal
