module

public import Michael.Model.GroundMichaelIndependence
public import Michael.Forcing.GroundReduction

/-! # The internal forcing theorem in every model of ZFC + CH

Downward Löwenheim--Skolem removes external countability for the first-order
assertion that a suitable forcing order exists. This does not assert that
an arbitrary uncountable model has a generic filter in the ambient universe.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u

theorem groundExtension_all_ch :
    ∀ (M : Type u) [language.Structure M], M ⊨ zfcCH → groundExtension M :=
  groundExtension_iff_countable.mpr (by intro M _ _ h; exact groundExtension_of_ch h)

theorem zfcCH_models_groundExtension : zfcCH ⊨ᵇ groundExtensionF := by
  apply _root_.FirstOrder.Language.Theory.models_sentence_iff.mpr
  intro M
  exact (realize_groundExtension M).mpr (groundExtension_all_ch M M.is_model)

end Michael.Internal
