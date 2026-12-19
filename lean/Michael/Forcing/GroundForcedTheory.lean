module

public import Michael.Forcing.GroundModelZFC
import all Michael.Forcing.GroundReduction

/-!
# Internal forcing of the ZFC theory in every ground

The forcing relation for a fixed sentence is first-order in the ground.
Its validity in every countable ground therefore implies validity in
arbitrary grounds. This permits using generic quotients in the proof
without assuming that a generic over an uncountable ground already exists.

This argument transfers the object theory and its semantic consequences.
It supplies neither the particular Michael order nor an internalization
of a proof about the ambient type universe.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory Cardinal
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {P R t p : M}

/-- Every internal order with a greatest condition forces φ at its top. -/
def forcedInEveryOrderF (φ : language.Sentence) : language.Sentence :=
  allQ (allQ (allQ (impQ (forcingOrderF 0 1 2)
    (groundForcesF φ 0 1 2 default))))

theorem realize_forcedInEveryOrder (M : Type u) [language.Structure M] (φ : language.Sentence) :
    (M ⊨ forcedInEveryOrderF φ) ↔
      ∀ P R t : M, forcingOrder P R t → groundForces P R φ t default := by
  change (BoundedFormula.Realize (forcedInEveryOrderF φ) (default : Empty → M) default) ↔ _
  have hv (v : Fin 3 → M) : v ∘ (default : Fin 0 → Fin 3) = (default : Fin 0 → M) :=
    Subsingleton.elim _ _
  simp only [forcedInEveryOrderF,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_forcingOrder,realize_groundForces,hv]
  rfl

/-- A fixed first-order assertion can be checked in the countable
elementary substructures of models of the given theory. The structures
and their substructures reside in the same type universe. -/
theorem valid_of_countable_models (T : language.Theory) (φ : language.Sentence)
    (h : ∀ (N : Type u) [language.Structure N] [Countable N], N ⊨ T → N ⊨ φ)
    (hm : M ⊨ T) : M ⊨ φ := by
  rcases le_total #M ℵ₀ with hc | hc
  · let := mk_le_aleph0_iff.mp hc
    exact h M hm
  obtain ⟨S,_,hs⟩ := language.exists_elementarySubstructure_card_eq (∅ : Set M)
    (ℵ₀ : Cardinal.{0}) le_rfl (by simp)
    (by simpa only [lift_uzero] using membership_card_le)
    (by simpa only [lift_uzero,lift_aleph0] using hc)
  rw [lift_uzero,lift_aleph0] at hs
  let := mk_le_aleph0_iff.mp hs.le
  exact (S.realize_sentence φ).mp (h S ((S.theory_model_iff T).mpr hm))

variable [hz : M ⊨ ZFC.theory]

/-- Any sentence valid in all ZFC models in this universe is forced at
every condition of every internal order with a top in the prescribed
ground. No CH or external countability assumption on M is needed. -/
theorem forcingOrder.forces_of_models (ho : forcingOrder P R t) (hp : belongs p P)
    (φ : language.Sentence)
    (h : ∀ (N : Type u) [language.Structure N], N ⊨ ZFC.theory → N ⊨ φ) :
    groundForces P R φ p default := by
  have ht : M ⊨ forcedInEveryOrderF φ := by
    apply valid_of_countable_models ZFC.theory _ _ hz
    intro N _ _ hN
    apply (realize_forcedInEveryOrder N φ).mpr
    intro A B s hs
    have hf := (groundForces_iff_generics hs.preorder hs.2.2.2.1 φ default).mpr
      (fun _ hg _ => by
        rw [Unique.eq_default (hg.interpret hs.preorder ∘ (default : Fin 0 → GroundName A))]
        exact h _ (hg.zfc hs))
    rw [Unique.eq_default (Subtype.val ∘ (default : Fin 0 → GroundName A))] at hf
    exact hf
  exact ((realize_forcedInEveryOrder M φ).mp ht P R t ho).strengthen
    ho.preorder (ho.2.2.2.2 p hp)

/-- Every standard axiom, including every instance of the schemas of
the object theory, is forced by each ground condition. -/
theorem forcingOrder.forces_zfc (ho : forcingOrder P R t) (hp : belongs p P)
    (φ : language.Sentence) (hφ : φ ∈ ZFC.theory) : groundForces P R φ p default :=
  ho.forces_of_models hp φ (fun _ _ h => h.realize_of_mem _ hφ)

/-- An explicit object-theory derivation is another sufficient input. -/
theorem forcingOrder.forces_of_provable (ho : forcingOrder P R t) (hp : belongs p P)
    {φ : language.Sentence} (hφ : BooleanValued.SetTheory.Theory.Provable ZFC.theory φ) :
    groundForces P R φ p default := by
  apply ho.forces_of_models hp φ
  intro N _ hN
  apply (ordinary_sentence φ).mp
  exact BooleanValued.FirstOrder.Theory.Provable.isTrue
    (ordinaryInterpretation N) (ordinary_lawful N)
    (fun ψ hψ => (ordinary_sentence ψ).mpr (hN.realize_of_mem ψ hψ)) hφ

end Michael.Internal
