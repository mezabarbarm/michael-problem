module

public import Michael.Forcing.GroundModelEmbedding
public import Michael.Forcing.GroundReduction

/-!
# External meaning of the internal Michael forcing sentence

For any prescribed ground, truth and cardinal preservation follow in
every generic quotient from the corresponding internal forcing statement.
For a countable ground the converse holds too and there are generics
through every condition. The final equivalence does not assert that the
required internal forcing order has already been constructed in each model.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t : M} {G : Set M}

namespace GroundGeneric

/-- All internal cardinals are considered. The embedding is the canonical
one from the given model into the extension by the actual filter G. -/
def michaelConclusion (hg : GroundGeneric P R G) (ho : forcingOrder P R t) : Prop :=
  noMichael (hg.Extension ho.preorder) ∧
    ∀ κ : M, cardinalSet κ → cardinalSet (hg.embed ho κ)

theorem of_groundConclusion (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (h : groundConclusion P R t) : hg.michaelConclusion ho := by
  refine ⟨(realize_noMichael _).mp ((hg.sentence_truth ho.preorder noMichaelF).mpr
    ⟨t,hg.top_mem ho,h.1⟩),fun κ hκ => ?_⟩
  obtain ⟨a,ha,hf⟩ := h.2 κ hκ
  have e := ha.unique (ho.checked κ)
  rw [e] at hf
  have hu := (hg.truth ho.preorder (cardinalSetF (0 : Fin 1)) (fun _ => ho.check κ)).mpr
    ⟨t,hg.top_mem ho,hf⟩
  exact (realize_cardinalSet _ _ _).mp hu

end GroundGeneric

/-- Existence of generics and exact semantics, simultaneously. Requiring
a generic through each condition keeps the right side nonvacuous. -/
def genericConclusion (ho : forcingOrder P R t) : Prop :=
  (∀ p, belongs p P → ∃ G, p ∈ G ∧ GroundGeneric P R G) ∧
  ∀ G (hg : GroundGeneric P R G), hg.michaelConclusion ho

theorem groundConclusion_iff_generic [Countable M] (ho : forcingOrder P R t) :
    groundConclusion P R t ↔ genericConclusion ho := by
  constructor
  · exact fun h => ⟨fun _ hp => exists_groundGeneric ho.preorder hp,
      fun _ hg => hg.of_groundConclusion ho h⟩
  · rintro ⟨_,h⟩
    constructor
    · have hf := (groundForces_iff_generics ho.preorder ho.2.2.2.1 noMichaelF default).mpr
        (fun G hg _ => by
          rw [Unique.eq_default (hg.interpret ho.preorder ∘ (default : Fin 0 → GroundName P))]
          exact (realize_noMichael _).mpr (h G hg).1)
      rw [Unique.eq_default (Subtype.val ∘ (default : Fin 0 → GroundName P))] at hf
      exact hf
    · intro κ hκ
      refine ⟨_,ho.checked κ,?_⟩
      apply (groundForces_iff_generics ho.preorder ho.2.2.2.1
        (cardinalSetF (0 : Fin 1)) (fun _ => ho.check κ)).mpr
      intro G hg _
      exact (realize_cardinalSet _ _ _).mpr ((h G hg).2 κ hκ)

/-- A semantic reduction of the uniform internal target. This is an
equivalence, without an assumption that the order exists in every model.
The right side still requires a proof for every countable model of the
object theory, including models that are externally ill-founded. -/
theorem groundExtension_iff_generic :
    (∀ (M : Type u) [language.Structure M], M ⊨ zfcCH → groundExtension M) ↔
      (∀ (M : Type) [language.Structure M] [Countable M] (h : M ⊨ zfcCH),
        letI : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp h).1
        ∃ P R t : M, ∃ ho : forcingOrder P R t, genericConclusion ho) := by
  rw [groundExtension_iff_countable]
  constructor
  · intro h N _ _ hz
    let : N ⊨ ZFC.theory := ((model_zfcCH_iff N).mp hz).1
    obtain ⟨P,R,t,ho,hc⟩ := h N hz
    exact ⟨P,R,t,ho,(groundConclusion_iff_generic ho).mp hc⟩
  · intro h N _ _ hz
    let : N ⊨ ZFC.theory := ((model_zfcCH_iff N).mp hz).1
    obtain ⟨P,R,t,ho,hc⟩ := h N hz
    exact ⟨P,R,t,ho,(groundConclusion_iff_generic ho).mpr hc⟩

end Michael.Internal
