module

public import Michael.Forcing.GroundRegularSpan
public import Michael.Forcing.GroundBitValues
public import Michael.Forcing.GroundGenericMasters

/-! # Dense tests for regular values and agreement below a master condition -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundRegularDecisions (P R A D : M) : Prop :=
  ∀ d, belongs d D ↔ belongs d P ∧
    (belongs d A ∨ ∀ r, graphAt R r d → ¬belongs r A)

def groundRegularDecisionsF (P R A D : Fin n) : Code n :=
  let d := Fin.last n
  let r := Fin.last (n+1)
  allQ (iffQ (belongsF d D.castSucc) (belongsF d P.castSucc ⊓
    (belongsF d A.castSucc ⊔ allQ (impQ
      (graphAtF R.castSucc.castSucc r d.castSucc)
      (notQ (belongsF r A.castSucc.castSucc))))))

theorem realize_groundRegularDecisions (P R A D : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRegularDecisionsF P R A D).Realize e v ↔
      groundRegularDecisions (v P) (v R) (v A) (v D) := by
  simp only [groundRegularDecisionsF,groundRegularDecisions,allQ,iffQ,impQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_imp,
    BoundedFormula.realize_not,BoundedFormula.realize_inf,BoundedFormula.realize_sup,
    realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {P R A D X V E U Z B q : M}

theorem ground_regular_decisions (P R A : M) : ∃! D, groundRegularDecisions P R A D := by
  obtain ⟨D,hD⟩ := ground_separate P (belongsF 2 1 ⊔
    allQ (impQ (graphAtF 0 3 2) (notQ (belongsF 3 1)))) ![R,A]
  have hd : groundRegularDecisions P R A D := by
    intro d
    simp only [hD,allQ,impQ,notQ,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_not,BoundedFormula.realize_sup,
      realize_belongs,realize_graphAt]
    rfl
  exact ⟨D,hd,fun _ h => extensionality (fun d => (h d).trans (hd d).symm)⟩

theorem groundRegularDecisions.dense (h : groundRegularDecisions P R A D)
    (ho : preorderOn P R) : groundDense P R D := by
  refine ⟨fun d hd => ((h d).mp hd).1,fun p hp => ?_⟩
  by_cases he : ∃ r, graphAt R r p ∧ belongs r A
  · obtain ⟨r,hr,ha⟩ := he
    exact ⟨r,(h r).mpr ⟨(ho.2.1 _ _ hr).1,.inl ha⟩,hr⟩
  exact ⟨p,(h p).mpr ⟨hp,.inr (fun r hr ha => he ⟨r,hr,ha⟩)⟩,ho.1 p hp⟩

theorem groundBits.regular_tests (hv : groundBits P R X V) (ho : preorderOn P R) :
    ∃ E, embeds E X ∧ groundDenseFamily P R E ∧
      ∀ i A, graphAt V i A → ∃ D, belongs D E ∧ groundRegularDecisions P R A D := by
  let φ : Code 5 := exQ (graphAtF 0 3 5 ⊓ groundRegularDecisionsF 1 2 5 4)
  have eq (i D : M) : φ.Realize default (Fin.snoc (Fin.snoc ![V,P,R] i) D) ↔
      ∃ A, graphAt V i A ∧ groundRegularDecisions P R A D := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundRegularDecisions]
    rfl
  obtain ⟨E,F,hF,he⟩ := ground_function X φ ![V,P,R] (by
    intro i hi
    simp only [eq]
    obtain ⟨A,hA,_⟩ := hv.1.entry hi
    obtain ⟨D,hD,hu⟩ := ground_regular_decisions P R A
    refine ⟨D,⟨A,hA,hD⟩,?_⟩
    rintro D' ⟨A',hA',hD'⟩
    obtain rfl := hv.1.single hA hA'
    exact hu _ hD')
  simp only [eq] at he
  refine ⟨E,hF.reverse,?_,?_⟩
  · intro D hD
    obtain ⟨i,hi,hiD⟩ := hF.2 D hD
    exact ((he i hi D).mp hiD).choose_spec.2.dense ho
  · intro i A hA
    have hi := hv.1.domain hA
    obtain ⟨D,hD,hiD,_⟩ := hF.1.2 i hi
    obtain ⟨A',hA',hd⟩ := (he i hi D).mp hiD
    obtain rfl := hv.1.single hA hA'
    exact ⟨D,hD,hd⟩

theorem groundRegularDecisions.span_agrees (h : groundRegularDecisions P R A D)
    (ho : preorderOn P R) (hA : groundRegular P R A)
    (hm : groundMaster R U E q) (hD : belongs D E)
    (hZ : ∀ d, belongs d Z ↔ belongs d U ∧ belongs d A)
    (hs : groundRegularSpan P R Z B) :
    ∀ p, graphAt R p q → (belongs p A ↔ belongs p B) := by
  have sub : isSubset B A := hs.least ho hA (fun d hd => ((hZ d).mp hd).2)
  intro p hpq
  refine ⟨?_,fun hp => sub p hp⟩
  intro hpA
  apply (hs p).mpr
  refine ⟨(ho.2.1 _ _ hpq).1,?_⟩
  intro r hrp
  obtain ⟨d,hdU,hdD,s,hsr,hsd⟩ := hm D hD r (ho.2.2 _ _ _ hrp hpq)
  have hdA : belongs d A := by
    rcases ((h d).mp hdD).2 with hdA | hn
    · exact hdA
    exact False.elim (hn s hsd (hA.1.2 p s (ho.2.2 _ _ _ hsr hrp) hpA))
  exact ⟨d,(hZ d).mpr ⟨hdU,hdA⟩,s,hsr,hsd⟩

end Michael.Internal
