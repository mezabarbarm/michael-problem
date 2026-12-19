module

public import Michael.Forcing.GroundModelCardinals
public import Michael.Forcing.GroundModelZF
public import Michael.Forcing.GroundModelChoice

/-!
# The generic extension over a prescribed model of ZFC

All extension facts follow from the order and the generic filter over
the given structure. For externally countable grounds we construct the
filter through an arbitrary condition. The Michael application additionally
requires the internal forcing statement for the chosen order. The final
equivalence isolates that outstanding uniform existence problem.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t p : M} {G : Set M}

namespace GroundGeneric

theorem zfc (hg : GroundGeneric P R G) (ho : forcingOrder P R t) :
    hg.Extension ho.preorder ⊨ ZFC.theory where
  realize_of_mem φ h := by
    cases h with
    | zf hφ => exact (hg.zf ho).realize_of_mem _ hφ
    | choice => exact hg.choice_axiom ho.preorder

/-- The carrier, embedding and valuation are the specific constructions
from the names of M and the given filter. No arbitrary model of the
conclusion can be substituted for this quotient. -/
structure ExtensionFacts (hg : GroundGeneric P R G) (ho : forcingOrder P R t) : Prop where
  model : hg.Extension ho.preorder ⊨ ZFC.theory
  injective : Function.Injective (hg.embed ho)
  membership : ∀ x y, belongs (hg.embed ho x) (hg.embed ho y) ↔ belongs x y
  end_extension : ∀ u y, belongs u (hg.embed ho y) ↔ ∃ x, belongs x y ∧ u = hg.embed ho x
  ordinals : ∀ A, ordinalSet A ↔ ∃ β : M, ordinalSet β ∧ A = hg.embed ho β
  order : forcingOrder (hg.embed ho P) (hg.embed ho R) (hg.embed ho t)
  generic : ∃ H : hg.Extension ho.preorder,
    (∀ u, belongs u H ↔ ∃ q ∈ G, u = hg.embed ho q) ∧
    filterOn (hg.embed ho P) (hg.embed ho R) H ∧
    ∀ D, groundDense P R D → ∃ q ∈ G,
      belongs (hg.embed ho q) H ∧ belongs (hg.embed ho q) (hg.embed ho D)
  names : Function.Surjective (hg.interpret ho.preorder)
  valuation : ∀ u (y : GroundName P), belongs u (hg.interpret ho.preorder y) ↔
    ∃ s ∈ G, ∃ z, ∃ h : graphAt y.val z s,
      u = hg.interpret ho.preorder ⟨z,y.property.child h⟩
  truth : ∀ {n : ℕ} (φ : Code n) (v : Fin n → GroundName P),
    φ.Realize default (hg.interpret ho.preorder ∘ v) ↔
      ∃ q ∈ G, groundForces P R φ q (Subtype.val ∘ v)

theorem extension_facts (hg : GroundGeneric P R G) (ho : forcingOrder P R t) :
    hg.ExtensionFacts ho where
  model := hg.zfc ho
  injective := hg.embed_injective ho
  membership := hg.embed_mem ho
  end_extension := hg.belongs_embed_iff ho
  ordinals A := by
    refine ⟨hg.no_new_ordinals ho A,?_⟩
    rintro ⟨β,hβ,rfl⟩
    exact (hg.embed_ordinal ho β).mpr hβ
  order := hg.embed_order ho
  generic := hg.generic_filter ho
  names := hg.interpret_surjective ho.preorder
  valuation := hg.belongs_iff_entry ho.preorder
  truth := hg.truth ho.preorder

/-- Application to the internal Michael target. This implication is valid
for grounds of arbitrary external size whenever the given generic exists. -/
theorem michael_extension (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (hc : groundConclusion P R t) :
    hg.ExtensionFacts ho ∧ noMichael (hg.Extension ho.preorder) ∧
    ∀ K : hg.Extension ho.preorder,
      cardinalSet K ↔ ∃ κ : M, cardinalSet κ ∧ K = hg.embed ho κ :=
  ⟨hg.extension_facts ho,(hg.of_groundConclusion ho hc).1,hg.same_cardinals ho hc⟩

end GroundGeneric

/-- No genericity assumption on the input. This applies to every internal
order with a greatest condition in any externally countable model of ZFC. -/
theorem forcingOrder.exists_generic_extension [Countable M] (ho : forcingOrder P R t)
    (hp : belongs p P) :
    ∃ G, ∃ hg : GroundGeneric P R G, p ∈ G ∧ hg.ExtensionFacts ho := by
  obtain ⟨G,hp',hg⟩ := exists_groundGeneric ho.preorder hp
  exact ⟨G,hg,hp',hg.extension_facts ho⟩

/-- External construction through the prescribed condition, under exactly
the extra internal statement needed for the Michael application. -/
theorem forcingOrder.exists_michael_extension [Countable M] (ho : forcingOrder P R t)
    (hc : groundConclusion P R t) (hp : belongs p P) :
    ∃ G, ∃ hg : GroundGeneric P R G, p ∈ G ∧ hg.ExtensionFacts ho ∧
      noMichael (hg.Extension ho.preorder) ∧
      ∀ K : hg.Extension ho.preorder,
        cardinalSet K ↔ ∃ κ : M, cardinalSet κ ∧ K = hg.embed ho κ := by
  obtain ⟨G,hp',hg⟩ := exists_groundGeneric ho.preorder hp
  exact ⟨G,hg,hp',hg.michael_extension ho hc⟩

/-- Exact external criterion for the order, including existence through
every condition and the conclusion in *every* generic extension. -/
def genericMichaelOrder (ho : forcingOrder P R t) : Prop :=
  (∀ p, belongs p P → ∃ G, ∃ hg : GroundGeneric P R G, p ∈ G ∧ hg.ExtensionFacts ho) ∧
  ∀ G (hg : GroundGeneric P R G), hg.ExtensionFacts ho ∧
    noMichael (hg.Extension ho.preorder) ∧
    ∀ K : hg.Extension ho.preorder,
      cardinalSet K ↔ ∃ κ : M, cardinalSet κ ∧ K = hg.embed ho κ

theorem groundConclusion_iff_extensions [Countable M] (ho : forcingOrder P R t) :
    groundConclusion P R t ↔ genericMichaelOrder ho := by
  constructor
  · exact fun h => ⟨fun _ hp => ho.exists_generic_extension hp,fun _ hg => hg.michael_extension ho h⟩
  · rintro ⟨hex,h⟩
    apply (groundConclusion_iff_generic ho).mpr
    constructor
    · intro p hp
      obtain ⟨G,hg,hp',_⟩ := hex p hp
      exact ⟨G,hp',hg⟩
    · intro G hg
      obtain ⟨_,hn,hk⟩ := h G hg
      exact ⟨hn,fun κ hκ => (hk _).mpr ⟨κ,hκ,rfl⟩⟩

/-- The literal internal existence statement is equivalent to the
following countable-ground criterion with genuine generic extensions.
This theorem proves the equivalence and leaves the common existence
problem open. -/
theorem groundExtension_iff_generic_extensions :
    (∀ (M : Type u) [language.Structure M], M ⊨ zfcCH → groundExtension M) ↔
      (∀ (M : Type) [language.Structure M] [Countable M] (h : M ⊨ zfcCH),
        letI : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp h).1
        ∃ P R t : M, ∃ ho : forcingOrder P R t, genericMichaelOrder ho) := by
  rw [groundExtension_iff_countable]
  constructor
  · intro h N _ _ hz
    let : N ⊨ ZFC.theory := ((model_zfcCH_iff N).mp hz).1
    obtain ⟨P,R,t,ho,hc⟩ := h N hz
    exact ⟨P,R,t,ho,(groundConclusion_iff_extensions ho).mp hc⟩
  · intro h N _ _ hz
    let : N ⊨ ZFC.theory := ((model_zfcCH_iff N).mp hz).1
    obtain ⟨P,R,t,ho,hc⟩ := h N hz
    exact ⟨P,R,t,ho,(groundConclusion_iff_extensions ho).mpr hc⟩

end Michael.Internal
