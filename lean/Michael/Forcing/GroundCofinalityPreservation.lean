module

public import Michael.Forcing.GroundCapturedFunctions

/-!
# Preservation of internal bounds for countable subsets

The semantic proof for externally countable grounds is a fixed first-order
assertion. Transfer to arbitrary grounds yields an internal forcing theorem;
its application to a given generic needs no countability assumption.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundBoundsPreservation (P R t w δ : M) : Prop :=
  ∃ a b, checkedName P t w a ∧ checkedName P t δ b ∧
    groundForces P R (groundCountableBoundsF (0 : Fin 2) 1) t ![a,b]

def groundBoundsPreservationF (P R t w δ : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc
  let a := (Fin.last n).castSucc
  let b := Fin.last (n+1)
  exQ (exQ (checkedNameF (l P) (l t) (l w) a ⊓
    (checkedNameF (l P) (l t) (l δ) b ⊓
      groundForcesF (groundCountableBoundsF (0 : Fin 2) 1) (l P) (l R) (l t) ![a,b])))

theorem realize_groundBoundsPreservation (P R t w δ : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBoundsPreservationF P R t w δ).Realize e v ↔
      groundBoundsPreservation (v P) (v R) (v t) (v w) (v δ) := by
  have hcomp {k : ℕ} (a : Fin k → M) (i j : Fin k) : a ∘ ![i,j] = ![a i,a j] := by
    funext x
    fin_cases x <;> rfl
  simp only [groundBoundsPreservationF,groundBoundsPreservation,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_checkedName,
    realize_groundForces,hcomp,Fin.snoc_last,Fin.snoc_castSucc]

def groundBoundsCriterionF : language.Sentence :=
  allQ (allQ (allQ (allQ (allQ (impQ
    (forcingOrderF 0 1 2 ⊓ (omegaSetF 3 ⊓
      (groundMasterSupplyF 0 1 3 ⊓ groundCountableBoundsF 3 4)))
    (groundBoundsPreservationF 0 1 2 3 4))))))

theorem realize_groundBoundsCriterion (M : Type u) [language.Structure M] :
    (M ⊨ groundBoundsCriterionF) ↔ ∀ P R t w δ : M,
      forcingOrder P R t → omegaSet w → groundMasterSupply P R w →
        groundCountableBounds w δ → groundBoundsPreservation P R t w δ := by
  change BoundedFormula.Realize groundBoundsCriterionF
    (default : Empty → M) (default : Fin 0 → M) ↔ _
  simp only [groundBoundsCriterionF,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_forcingOrder,
    realize_omegaSet,realize_groundMasterSupply,realize_groundCountableBounds,
    realize_groundBoundsPreservation,and_imp]
  rfl

variable [hz : M ⊨ ZFC.theory] {P R t w δ : M}

theorem forcingOrder.preserves_countableBounds (ho : forcingOrder P R t)
    (hw : omegaSet w) (hm : groundMasterSupply P R w)
    (hδ : groundCountableBounds w δ) :
    groundForces P R (groundCountableBoundsF (0 : Fin 2) 1) t
      ![(ho.check w).val,(ho.check δ).val] := by
  have h : M ⊨ groundBoundsCriterionF := by
    apply valid_of_countable_models ZFC.theory _ _ hz
    intro N _ _ hN
    let : N ⊨ ZFC.theory := hN
    apply (realize_groundBoundsCriterion N).mpr
    intro Q S u v d hq hv hm hd
    refine ⟨_,_,hq.checked v,hq.checked d,?_⟩
    let V : Fin 2 → GroundName Q := ![hq.check v,hq.check d]
    have hV : Subtype.val ∘ V = ![(hq.check v).val,(hq.check d).val] := by
      funext i
      fin_cases i <;> rfl
    rw [← hV]
    apply (groundForces_iff_generics hq.preorder hq.2.2.2.1
      (groundCountableBoundsF (0 : Fin 2) 1) V).mpr
    intro G hg _
    exact (realize_groundCountableBounds _ _ _ _).mpr (hg.countable_bounds hq hv hm hd)
  obtain ⟨a,b,ha,hb,hf⟩ := (realize_groundBoundsCriterion M).mp h P R t w δ ho hw hm hδ
  rw [ha.unique (ho.checked w),hb.unique (ho.checked δ)] at hf
  exact hf

theorem GroundGeneric.embed_countableBounds {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hm : groundMasterSupply P R w)
    (hδ : groundCountableBounds w δ) :
    groundCountableBounds (hg.embed ho w) (hg.embed ho δ) := by
  let V : Fin 2 → GroundName P := ![ho.check w,ho.check δ]
  have hV : Subtype.val ∘ V = ![(ho.check w).val,(ho.check δ).val] := by
    funext i
    fin_cases i <;> rfl
  have h := (hg.truth ho.preorder (groundCountableBoundsF (0 : Fin 2) 1) V).mpr
    ⟨t,hg.top_mem ho,by rw [hV]; exact ho.preserves_countableBounds hw hm hδ⟩
  exact (realize_groundCountableBounds _ _ _ _).mp h

end Michael.Internal
