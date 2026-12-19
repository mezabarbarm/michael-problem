module

public import Michael.Forcing.GroundRelativeLaverTableValid
public import Michael.Forcing.GroundTransitive

/-! # Closing one parameter hull under all tests and selectors

It suffices to close under formation and decomposition of ordered pairs
in the parameter set, and evaluation of internal functions. Transitivity
is imposed only on the ambient set, never on the countable hull.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t w I H X U x d f g E Y A T J z : M}

def groundLaverTableClosed (I H U : M) : Prop :=
  (∀ x f g E Y, belongs x I → groundLaverIndex x f g E Y →
    belongs f U → belongs g U → belongs E U → belongs Y U → belongs x U) ∧
  ∀ x T J, belongs x U → atomLookup H x T J → belongs T U ∧ belongs J U ∧
    ∀ d A, belongs d U → graphAt J d A → belongs A U

variable [M ⊨ ZFC.theory]

theorem transitiveSet.pair_entries {a b : M} (hX : transitiveSet X)
    (hz : belongs z X) (hp : pairCode z a b) : belongs a X ∧ belongs b X := by
  obtain ⟨c,hc⟩ := doubleton_exists a b
  have hcX := hX z hz c ((hp c).mpr (.inr hc))
  exact ⟨hX c hcX a ((hc a).mpr (.inl rfl)),hX c hcX b ((hc b).mpr (.inr rfl))⟩

theorem transitiveSet.graph_value {a b : M} (hX : transitiveSet X)
    (hf : belongs f X) (h : graphAt f a b) : belongs b X := by
  obtain ⟨q,hq,hp⟩ := h
  exact (hX.pair_entries (hX f hf q hq) hp).2

theorem groundClosedSets.transitive_eval (hw : omegaSet w) (hX : transitiveSet X) :
    groundClosedSets w X (fun U => ∀ f a b, belongs f U → belongs a U →
      graphAt f a b → ∀ D, functionOn f D → belongs b U) := by
  have hc := groundClosedSets.binary hw X (graphAtF 0 1 2 ⊓ exQ (functionOnF 0 3))
    (default : Fin 0 → M) (fun f a b => graphAt f a b ∧ ∃ D, functionOn f D) (by
      intro f a b
      simp only [groundStep,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_functionOn]
      rfl) (by
      rintro f a b b' ⟨h,_,hf⟩ ⟨h',_⟩
      exact hf.single h h')
  apply hc.imp
  intro U hu _ h f a b hf ha hb D hD
  exact h _ hf _ ha b (hX.graph_value (hu f hf) hb) ⟨hb,D,hD⟩

theorem groundLaverTestTable.closed (h : groundLaverTestTable P R t w I H)
    (hw : omegaSet w) (hX : transitiveSet X) (hI : isSubset I X) (hH : belongs H X) :
    groundClosedSets w X (groundLaverTableClosed I H) := by
  have hc := (groundClosedSets.pair hw X).and hw ((groundClosedSets.unpair hw X).and hw
    ((groundClosedSets.transitive_eval hw hX).and hw (groundClosedSets.constant hw hH)))
  apply hc.imp
  rintro U hu _ ⟨hpair,hun,heval,hconst⟩
  constructor
  · rintro x f g E Y hx ⟨a,b,hx',ha,hb⟩ hf hg hE hY
    obtain ⟨haX,hbX⟩ := hX.pair_entries (hI _ hx) hx'
    exact hpair a (hpair f hf g hg a haX ha) b (hpair E hE Y hY b hbX hb) x (hI _ hx) hx'
  · rintro x T J hx ⟨z,hp,hz⟩
    have hzU := heval H x z (hconst x hx) hx hz I h.1
    obtain ⟨htX,hjX⟩ := hX.pair_entries (hu z hzU) hp
    obtain ⟨ht,hj⟩ := hun z hzU T J htX hjX hp
    have hr := h.read (T := T) (J := J) ⟨z,hp,hz⟩
    exact ⟨ht,hj,fun d A hd hA => heval J d A hj hd hA T hr.2.1⟩

/-- Enlarge any starting parameter set to one supporting simultaneous
closure. This does not yet require properness or the Laver property. -/
theorem groundLaverTestTable.parameters (h : groundLaverTestTable P R t w I H)
    (hw : omegaSet w) (A : M) :
    ∃ X, isSubset A X ∧ isSubset I X ∧ belongs H X ∧ transitiveSet X ∧
      groundClosedSets w X (groundLaverTableClosed I H) := by
  obtain ⟨V,hV⟩ := ground_union₂ A I
  obtain ⟨Z,hZ⟩ := doubleton_exists V H
  obtain ⟨X,hz,hX⟩ := ground_transitive_bound Z
  have hv := hX Z hz V ((hZ V).mpr (.inl rfl))
  have hh := hX Z hz H ((hZ H).mpr (.inr rfl))
  have hi : isSubset I X := fun _ hx => hX V hv _ ((hV _).mpr (.inr hx))
  exact ⟨X,fun _ hx => hX V hv _ ((hV _).mpr (.inl hx)),hi,hh,hX,h.closed hw hX hi hh⟩

end Michael.Internal
