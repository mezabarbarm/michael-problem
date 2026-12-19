module

public import Michael.Ultra.GroundTreeSeparation

/-!
# A first-order presentation of the internal order of trees

This presentation specifies the entries and an ultrafilter satisfying
the length and domination requirements. Further requirements on the
ultrafilter may be conjoined without affecting the order or size proofs.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w Ω L U P R t W K : M}

def groundUltraPresentation (w Ω L U P R t : M) : Prop :=
  groundUltraEntries w Ω ∧ groundUltraLengths w Ω L ∧ freeOn Ω U ∧
    groundLong Ω w L U ∧ groundUltraDomination Ω w U ∧
    groundUltraTrees Ω w L U P ∧ groundInclusionOrder P R ∧ groundUltraFull Ω w L t

def groundUltraPresentationF (w Ω L U P R t : Fin n) : Code n :=
  groundUltraEntriesF w Ω ⊓ (groundUltraLengthsF w Ω L ⊓ (groundFreeF Ω U ⊓
    (groundLongF Ω w L U ⊓ (groundUltraDominationF Ω w U ⊓
      (groundUltraTreesF Ω w L U P ⊓ (groundInclusionOrderF P R ⊓ groundUltraFullF Ω w L t))))))

variable [M ⊨ ZFC.theory]

theorem realize_groundUltraPresentation (w Ω L U P R t : Fin n)
    (a : Empty → M) (v : Fin n → M) :
    (groundUltraPresentationF w Ω L U P R t).Realize a v ↔
      groundUltraPresentation (v w) (v Ω) (v L) (v U) (v P) (v R) (v t) := by
  simp only [groundUltraPresentationF,groundUltraPresentation,BoundedFormula.realize_inf,
    realize_groundUltraEntries,realize_groundUltraLengths,realize_groundFree,realize_groundLong,
    realize_groundUltraDomination,realize_groundUltraTrees,realize_groundInclusionOrder,
    realize_groundUltraFull]

theorem groundUltraEntries.countable (hΩ : groundUltraEntries w Ω) (hw : omegaSet w) :
    embeds Ω w := by
  obtain ⟨D,hd,h⟩ := ground_ultra_entries hw
  obtain rfl : Ω = D := extensionality fun e => (hΩ e).trans (hd e).symm
  exact h

theorem groundUltraPresentation.laws (h : groundUltraPresentation w Ω L U P R t)
    (hw : omegaSet w) : forcingOrder P R t ∧ separativeOn P R ∧ groundChainBound P R w := by
  obtain ⟨hΩ,hl,hu,hU,_,hp,hr,ht⟩ := h
  exact ⟨hp.order hr ht hw hl.1 hU,hp.separative hr hw hu,
    hp.chain hr hu.1 hw (hΩ.countable hw)⟩

theorem groundUltraPresentation.small (h : groundUltraPresentation w Ω L U P R t)
    (hw : omegaSet w) (hW : powerSet W w) (hk : embeds W K) : embeds P K := by
  obtain ⟨hΩ,_,_,_,_,hp,_⟩ := h
  obtain ⟨E,he,_⟩ := ground_sequences Ω hw
  obtain ⟨D,hd⟩ := ground_powerset E
  exact embeds.of_subset (hp.bound he hd) (((he.countable hw (hΩ.countable hw)).powersets hd hW).trans hk)

theorem ground_ultra_presentation (hw : omegaSet w) :
    ∃ Ω L U P R t, groundUltraPresentation w Ω L U P R t ∧
      forcingOrder P R t ∧ separativeOn P R ∧ groundChainBound P R w := by
  obtain ⟨Ω,hΩ,_⟩ := ground_ultra_entries hw
  obtain ⟨L,hl,_⟩ := hΩ.lengths
  obtain ⟨U,hu,hU,hd⟩ := hΩ.dominating hw hl
  obtain ⟨P,hp,_⟩ := ground_ultra_trees Ω L U hw
  obtain ⟨R,hr,_⟩ := ground_inclusion_order P
  obtain ⟨t,ht,_⟩ := ground_ultra_full Ω L hw
  have h : groundUltraPresentation w Ω L U P R t := ⟨hΩ,hl,hu,hU,hd,hp,hr,ht⟩
  exact ⟨Ω,L,U,P,R,t,h,h.laws hw⟩

end Michael.Internal
