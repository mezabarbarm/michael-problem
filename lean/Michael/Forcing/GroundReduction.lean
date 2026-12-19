module

public import Mathlib.ModelTheory.Skolem
public import Michael.Forcing.GroundFormula

/-!
# Countable grounds suffice for internal forcing statements

All structures here use the language with equality and membership.
The countability is external. No transitivity, external well-foundedness,
or standardness of the natural numbers is imposed.
-/

@[expose] public section

set_option autoImplicit false

open Cardinal BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u v

private theorem membership_card_le : language.card ≤ ℵ₀ := by
  let : ∀ n, Subsingleton (language.Relations n) := by
    intro n
    change Subsingleton (BooleanValued.SetTheory.Relation n)
    constructor
    rintro a b
    cases a
    cases b
    rfl
  change #(language.Symbols) ≤ ℵ₀
  apply mk_le_aleph0_iff.mpr
  change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n, language.Relations n))
  infer_instance

private theorem countable_recode (φ : language.Sentence)
    (h : ∀ (M : Type v) [language.Structure M] [Countable M], M ⊨ zfcCH → M ⊨ φ)
    (M : Type u) [language.Structure M] [Countable M] (hz : M ⊨ zfcCH) :
    M ⊨ φ := by
  let : Small.{v} M := Countable.toSmall M
  let e := equivShrink.{v} M
  let : language.Structure (Shrink.{v} M) := e.inducedStructure
  let : Countable (Shrink.{v} M) := Function.Injective.countable e.symm.injective
  let i := e.inducedStructureEquiv (L := language)
  exact (StrongHomClass.realize_sentence i φ).mpr
    (h _ (StrongHomClass.theory_model i))

/-- Closed membership sentences over ZFC + CH can be tested on all externally
countable `Type 0` structures, even when the intended models are much larger. -/
theorem zfcCH_valid_iff_countable (φ : language.Sentence) :
    (∀ (M : Type u) [language.Structure M], M ⊨ zfcCH → M ⊨ φ) ↔
    (∀ (M : Type) [language.Structure M] [Countable M], M ⊨ zfcCH → M ⊨ φ) := by
  constructor
  · intro h M _ _ hz
    exact countable_recode.{0,u} φ (fun N _ _ => h N) M hz
  · intro h M _ hz
    rcases le_total #M ℵ₀ with hm | hm
    · let := mk_le_aleph0_iff.mp hm
      exact countable_recode φ h M hz
    obtain ⟨S, _, hs⟩ := language.exists_elementarySubstructure_card_eq (∅ : Set M)
      (ℵ₀ : Cardinal.{0}) le_rfl (by simp)
      (by simpa only [lift_uzero] using membership_card_le)
      (by simpa only [lift_uzero, lift_aleph0] using hm)
    rw [lift_uzero, lift_aleph0] at hs
    let : Countable S := mk_le_aleph0_iff.mp hs.le
    exact (S.realize_sentence φ).mp
      (countable_recode φ h S ((S.theory_model_iff zfcCH).mpr hz))

section Soundness

variable {M : Type u} [language.Structure M]

/-- The given ordinary structure as a Boolean interpretation with values
in Prop. No names or quotient are involved in this interpretation. -/
private def ordinaryInterpretation (M : Type u) [language.Structure M] :
    BooleanValued.FirstOrder.Structure language Prop M where
  eqVal := Eq
  funMap := fun f _ => nomatch f
  relMap := Structure.RelMap

private theorem ordinary_lawful (M : Type u) [language.Structure M] :
    BooleanValued.FirstOrder.LawfulStructure (ordinaryInterpretation M) where
  eq_refl _ := eq_true rfl
  eq_symm _ _ := propext eq_comm
  eq_trans _ _ _ := fun h => h.1.trans h.2
  fun_congr f := nomatch f
  rel_congr R a b := by
    intro h
    have he : ∀ i, a i = b i := by
      rw [← iInf_Prop_eq]
      exact h.1
    exact funext he ▸ h.2

private theorem ordinary_term {n : ℕ} (t : language.Term (Empty ⊕ Fin n))
    (v : Empty ⊕ Fin n → M) :
    BooleanValued.FirstOrder.Term.realize (ordinaryInterpretation M) v t = t.realize v := by
  cases t with
  | var _ => rfl
  | func f _ => exact nomatch f

private theorem ordinary_truth {n : ℕ} (φ : Code n) (a : Empty → M) (v : Fin n → M) :
    BooleanValued.FirstOrder.BoundedFormula.truth (ordinaryInterpretation M) φ a v =
      φ.Realize a v := by
  induction φ with
  | falsum => rfl
  | equal x y =>
    rw [BooleanValued.FirstOrder.BoundedFormula.truth_equal, ordinary_term, ordinary_term]
    rfl
  | rel R ts =>
    simp only [BooleanValued.FirstOrder.BoundedFormula.truth_rel, ordinary_term]
    rfl
  | imp φ ψ ihφ ihψ =>
    rw [BooleanValued.FirstOrder.BoundedFormula.truth_imp, ihφ, ihψ]
    rfl
  | all φ ih =>
    simp only [BooleanValued.FirstOrder.BoundedFormula.truth_all, iInf_Prop_eq, ih]
    rfl

private theorem ordinary_sentence (φ : language.Sentence) :
    BooleanValued.FirstOrder.Sentence.IsTrue (ordinaryInterpretation M) φ ↔ M ⊨ φ := by
  unfold BooleanValued.FirstOrder.Sentence.IsTrue BooleanValued.FirstOrder.Sentence.truth
    BooleanValued.FirstOrder.Formula.truth
  rw [ordinary_truth]
  suffices ∀ (a : Empty → M) (v : Fin 0 → M),
      BoundedFormula.Realize φ a v = ⊤ ↔ M ⊨ φ from this _ _
  intro a v
  rw [Unique.eq_default a, Unique.eq_default v]
  exact ⟨of_eq_true, eq_true⟩

/-- The sound direction from an actual formal derivation to truth in each
ground applies also to models that are externally ill-founded. -/
theorem zfcCH_realize_of_provable {φ : language.Sentence}
    (d : BooleanValued.SetTheory.Theory.Provable zfcCH φ)
    (M : Type u) [language.Structure M] (hz : M ⊨ zfcCH) : M ⊨ φ := by
  apply (ordinary_sentence φ).mp
  exact BooleanValued.FirstOrder.Theory.Provable.isTrue
    (ordinaryInterpretation M) (ordinary_lawful M)
    (fun ψ hψ => (ordinary_sentence ψ).mpr (hz.realize_of_mem ψ hψ)) d

end Soundness

/-- Exact reduction of the internal forcing goal. The right side still
quantifies over every countable ground, including nonstandard ones. -/
theorem groundExtension_iff_countable :
    (∀ (M : Type u) [language.Structure M], M ⊨ zfcCH → groundExtension M) ↔
    (∀ (M : Type) [language.Structure M] [Countable M], M ⊨ zfcCH → groundExtension M) := by
  simp only [← realize_groundExtension]
  exact zfcCH_valid_iff_countable groundExtensionF

/-- A derivation in the object theory suffices for the internal target
in every ground structure. The derivation itself is a required input. -/
theorem groundExtension_of_provable
    (d : BooleanValued.SetTheory.Theory.Provable zfcCH groundExtensionF)
    (M : Type u) [language.Structure M] (hz : M ⊨ zfcCH) : groundExtension M :=
  (realize_groundExtension M).mp (zfcCH_realize_of_provable d M hz)

end Michael.Internal
