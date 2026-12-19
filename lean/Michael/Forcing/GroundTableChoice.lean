module

public import Michael.Forcing.GroundRuleRecursion
public import Michael.Forcing.GroundChoice

/-!
# Choosing among several permissible comparison tables

All tables whose entries are triples of a proper history and two letters
lie in a single internal set bounded in terms of the alphabet graph. One
ground selector therefore suffices for the entire iteration. No definable
global choice function on the model is needed.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {κ K C w i U Y P t : M}

def groundTableBound (t P Y : M) : Prop :=
  ∀ a, belongs a t → ∃ p, belongs p P ∧ ∃ x, belongs x Y ∧ ∃ y, belongs y Y ∧
    ∃ z, pairCode z x y ∧ pairCode a p z

def groundTableBoundF (t P Y : Fin n) : Code n :=
  let a := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let p := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let x := (Fin.last (n+2)).castSucc.castSucc
  let y := (Fin.last (n+3)).castSucc
  let z := Fin.last (n+4)
  allQ (impQ (belongsF (Fin.last n) t.castSucc)
    (exQ (belongsF (Fin.last (n+1)) P.castSucc.castSucc ⊓
      exQ (belongsF (Fin.last (n+2)) Y.castSucc.castSucc.castSucc ⊓
        exQ (belongsF (Fin.last (n+3)) Y.castSucc.castSucc.castSucc.castSucc ⊓
          exQ (pairCodeF z x y ⊓ pairCodeF a p z))))))

theorem realize_groundTableBound (t P Y : Fin n) (d : Empty → M) (v : Fin n → M) :
    (groundTableBoundF t P Y).Realize d v ↔ groundTableBound (v t) (v P) (v Y) := by
  simp only [groundTableBoundF, groundTableBound, allQ, impQ, exQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_belongs, realize_pairCode, Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

/-- One bound simultaneously for all prefixes of the alphabet sequence.
The two power sets bound the graphs of histories and the tables of triples. -/
theorem ground_table_bound (hC : functionOn C κ) :
    ∃ W, ∀ i, isSubset i κ → ∀ Y, graphAt C i Y → ∀ P w, groundHistories P i C w →
      ∀ t, groundTableBound t P Y → belongs t W := by
  obtain ⟨B,hB⟩ := hC
  obtain ⟨V,hV⟩ := ground_union B
  obtain ⟨D,hD⟩ := ground_pair_bound κ V
  obtain ⟨H,hH⟩ := ground_powerset D
  obtain ⟨E,hE⟩ := ground_pair_bound V V
  obtain ⟨L,hL⟩ := ground_pair_bound H E
  obtain ⟨W,hW⟩ := ground_powerset L
  refine ⟨W,?_⟩
  intro i hi Y hY P w hP t ht
  have hc : functionOn C κ := ⟨B,hB⟩
  have hy (j Z x : M) (hz : graphAt C j Z) (hx : belongs x Z) : belongs x V :=
    (hV x).mpr ⟨Z,hB.value (hc.domain hz) hz,hx⟩
  apply (hW t).mpr
  intro a ha
  obtain ⟨p,hp,x,hx,y,hy',z,hz,hpair⟩ := ht a ha
  refine hL p ((hH p).mpr ?_) z (hE x (hy i Y x hY hx) y (hy i Y y hY hy') z hz) a hpair
  intro b hb
  have hp' := ((hP p).mp hp).1
  obtain ⟨_,hf⟩ := hp'.1
  obtain ⟨j,hj,u,_,hu⟩ := hf.1 _ hb
  obtain ⟨Z,hZ,huZ⟩ := hp'.2 j u ⟨b,hb,hu⟩
  exact hD j (hi j hj) u (hy j Z u hZ huZ) b hu

private def permittedStepF (φ : Code (n+3)) : Code (n+2+3) :=
  let C := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let w := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let i := (Fin.last (n+2)).castSucc.castSucc
  let U := (Fin.last (n+3)).castSucc
  let t := Fin.last (n+4)
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc
  groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b i) U) t) ⊓ groundTableLawsF t U i C w

omit [M ⊨ ZFC.theory] in
private theorem realize_permittedStep (φ : Code (n+3)) (v : Fin n → M) (C w i U t : M) :
    groundStep (permittedStepF φ) (Fin.snoc (Fin.snoc v C) w) i U t ↔
      groundStep φ v i U t ∧ groundTableLaws t U i C w := by
  simp only [groundStep, permittedStepF, BoundedFormula.realize_inf,
    realize_groundReindex, realize_groundTableLaws, Fin.comp_snoc,
    Fin.snoc_last, Fin.snoc_castSucc]
  simp only [Function.comp_def, Fin.snoc_castSucc]

/-- The step picks from the internal set of candidates in W by means
of the one fixed selector c. -/
def groundSelectedStepF (φ : Code (n+3)) : Code (n+2+3) :=
  let W := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let c := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc
  let i := (Fin.last (n+2)).castSucc.castSucc.castSucc.castSucc
  let U := (Fin.last (n+3)).castSucc.castSucc.castSucc
  let t := (Fin.last (n+4)).castSucc
  let S := Fin.last (n+5)
  let y := Fin.last (n+6)
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let step := groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b i) U) y)
  exQ (allQ (iffQ (belongsF y S.castSucc) (belongsF y W ⊓ step)) ⊓ graphAtF c S t)

omit [M ⊨ ZFC.theory] in
theorem realize_groundSelectedStep (φ : Code (n+3)) (v : Fin n → M) (W c i U t : M) :
    groundStep (groundSelectedStepF φ) (Fin.snoc (Fin.snoc v W) c) i U t ↔
      ∃ S, (∀ y, belongs y S ↔ belongs y W ∧ groundStep φ v i U y) ∧ graphAt c S t := by
  simp only [groundStep, groundSelectedStepF, exQ, allQ, iffQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_belongs, realize_graphAt, realize_groundReindex, Fin.comp_snoc,
    Fin.snoc_last, Fin.snoc_castSucc]
  simp only [Function.comp_def, Fin.snoc_castSucc]

/-- Uniformize an internal definable step, including a proof of its
original specification at every selected output. -/
theorem ground_step_selector (W : M) (φ : Code (n+3)) (v : Fin n → M) :
    ∃ c, (∀ i U, (∃ t, belongs t W ∧ groundStep φ v i U t) →
        ∃! t, groundStep (groundSelectedStepF φ) (Fin.snoc (Fin.snoc v W) c) i U t) ∧
      ∀ i U t, groundStep (groundSelectedStepF φ) (Fin.snoc (Fin.snoc v W) c) i U t →
        groundStep φ v i U t := by
  obtain ⟨c,hc,hchoose⟩ := ground_choice_subsets W
  refine ⟨c,?_,?_⟩
  · rintro i U ⟨t,ht,hφ⟩
    obtain ⟨S,hS⟩ := ground_separate W φ (Fin.snoc (Fin.snoc v i) U)
    have hs (y : M) : belongs y S ↔ belongs y W ∧ groundStep φ v i U y := hS y
    obtain ⟨x,hx,hu⟩ := hchoose S (fun _ h => ((hs _).mp h).1) ⟨t,(hs t).mpr ⟨ht,hφ⟩⟩
    simp only [realize_groundSelectedStep]
    refine ⟨x,⟨S,hs,hx⟩,?_⟩
    rintro y ⟨D,hd,hy⟩
    have he : D = S := extensionality fun z => (hd z).trans (hs z).symm
    exact hu y (he ▸ hy)
  · intro i U t h
    obtain ⟨S,hS,ht⟩ := (realize_groundSelectedStep _ _ _ _ _ _ _).mp h
    exact ((hS t).mp (hc S t ht).2).2

/-- A formula may admit several possible next tables. For each earlier
forcing order, existence of one bounded lawful table suffices. The actual
step used by the resulting iteration satisfies the original formula. -/
theorem ground_iteration_choice (hκ : ordinalSet κ) (hC : groundAlphabet κ K C) (w : M)
    (φ : Code (n+3)) (v : Fin n → M)
    (hstep : ∀ i, belongs i κ → ∀ U, functionOn U i → ∀ P R b Y,
      groundHistories P i C w → groundHistoryOrder R P U i → groundBlank b i →
      forcingOrder P R b → graphAt C i Y →
      ∃ t, groundStep φ v i U t ∧ groundTableLaws t U i C w ∧ groundTableBound t P Y) :
    ∃ T H R b, groundRules T κ C w ∧ recursiveEntries φ v T ∧
      groundHistories H κ C w ∧ groundHistoryOrder R H T κ ∧ groundBlank b κ ∧
      forcingOrder H R b := by
  obtain ⟨W,hW⟩ := ground_table_bound hC.1
  obtain ⟨c,hc,hs⟩ := ground_step_selector W (permittedStepF φ) (Fin.snoc (Fin.snoc v C) w)
  obtain ⟨T,H,R,b,hT,he,hH,hR,hb,ho⟩ := ground_iteration hκ hC w
    (groundSelectedStepF (permittedStepF φ))
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v C) w) W) c) (by
      intro i hi U hu P R b hP hR hb ho
      obtain ⟨Y,hY,_⟩ := hC.1.entry hi
      obtain ⟨t,ht,hl,htb⟩ := hstep i hi U hu P R b Y hP hR hb ho hY
      obtain ⟨s,hs',hu'⟩ := hc i U ⟨t,hW i (hκ.1 i hi) Y hY P w hP t htb,
        (realize_permittedStep _ _ _ _ _ _ _).mpr ⟨ht,hl⟩⟩
      exact ⟨s,⟨hs',((realize_permittedStep _ _ _ _ _ _ _).mp (hs i U s hs')).2⟩,
        fun _ h => hu' _ h.1⟩)
  refine ⟨T,H,R,b,hT,?_,hH,hR,hb,ho⟩
  intro i t ht
  obtain ⟨U,hu,hUT,h⟩ := he i t ht
  exact ⟨U,hu,hUT,((realize_permittedStep _ _ _ _ _ _ _).mp (hs i U t h)).1⟩

end Michael.Internal
