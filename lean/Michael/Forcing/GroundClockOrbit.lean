module

public import Michael.Forcing.GroundHistories
public import Michael.Forcing.GroundRecursion
public import Michael.Forcing.GroundNatural
public import Michael.Forcing.GroundProduct

/-! # Recursion in the internal omega with a clock and a state -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundClockStep (F b i g y : M) : Prop :=
  (isEmptySet i → y = b) ∧ ∀ j, isSuccessor j i → ∀ x, graphAt g j x →
    ∃ d, pairCode d j x ∧ graphAt F d y

def groundClockStepF (F b i g y : Fin n) : Code n :=
  let l := fun a : Fin n => a.castSucc.castSucc.castSucc
  let j := (Fin.last n).castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc
  let d := Fin.last (n+2)
  impQ (isEmptySetF i) (sameF y b) ⊓
    allQ (impQ (isSuccessorF (Fin.last n) i.castSucc)
      (allQ (impQ (graphAtF g.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
        (exQ (pairCodeF d j x ⊓ graphAtF (l F) d (l y))))))

theorem realize_groundClockStep (F b i g y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundClockStepF F b i g y).Realize e v ↔
      groundClockStep (v F) (v b) (v i) (v g) (v y) := by
  simp only [groundClockStepF,groundClockStep,allQ,exQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,realize_isEmptySet,realize_same,realize_isSuccessor,
    realize_graphAt,realize_pairCode,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w A D F b : M}

theorem ground_clock_orbit (hw : omegaSet w) (hD : groundProduct D w A)
    (hb : belongs b A) (hF : functionGraph F D A) :
    ∃ g, functionGraph g w A ∧ (∀ e, isEmptySet e → graphAt g e b) ∧
      ∀ i j x y, isSuccessor i j → graphAt g i x → graphAt g j y →
        ∃ d, pairCode d i x ∧ graphAt F d y := by
  let φ : Code 5 := groundClockStepF 0 1 2 3 4
  have eq (i g y : M) : groundStep φ ![F,b] i g y ↔ groundClockStep F b i g y :=
    realize_groundClockStep _ _ _ _ _ _ _
  obtain ⟨g,hg,_⟩ := ground_bounded_recursion w A hw.transitive φ ![F,b] (by
    intro i hi f hf
    simp only [eq]
    rcases hw.zero_or_successor hi with he | ⟨j,hj,hji⟩
    · refine ⟨b,⟨hb,fun _ => rfl,?_⟩,fun _ h => h.2.1 he⟩
      intro j hj
      exact (he j ((hj j).mpr (.inr rfl))).elim
    have hji' := (hji j).mpr (.inr rfl)
    obtain ⟨x,hx,hjx,_⟩ := hf.2 j hji'
    obtain ⟨d,hd⟩ := pairCode_exists j x
    have hdD := (hD d).mpr ⟨j,hj,x,hx,hd⟩
    obtain ⟨y,hy,hdy,hu⟩ := hF.2 d hdD
    refine ⟨y,⟨hy,fun he => (he j hji').elim,?_⟩,?_⟩
    · intro k hki z hkz
      have hkw := hw.transitive i hi k ((hki k).mpr (.inr rfl))
      have ek : k = j := (hji.injective (hw.member_ordinal hj) (hw.member_ordinal hkw) hki).symm
      subst k
      have ez : z = x := hf.single hji' hkz hjx
      subst z
      exact ⟨d,hd,hdy⟩
    · intro z hz
      obtain ⟨d',hd',hdz⟩ := hz.2.2 j hji x hjx
      have ed : d' = d := hd'.unique hd
      subst d'
      exact hu z hdz)
  refine ⟨g,hg.1,?_,?_⟩
  · intro e he
    obtain ⟨e',he',he0⟩ := hw.1.1
    have ee : e' = e := he0.unique he
    subst e'
    obtain ⟨y,_,hy,_⟩ := hg.1.2 e he'
    obtain ⟨f,_,_,hstep⟩ := hg.2 e y hy
    exact ((eq e f y).mp hstep).1 he ▸ hy
  · intro i j x y hij hix hjy
    obtain ⟨f,hf,hfg,hstep⟩ := hg.2 j y hjy
    have hr : groundRestriction f g j := ⟨⟨A,hf⟩,hfg⟩
    exact ((eq j f y).mp hstep).2 i hij x
      ((hr.at_iff ⟨A,hg.1⟩ ((hij i).mpr (.inr rfl)) x).mpr hix)

end Michael.Internal
