module

public import Michael.Model.GroundMichaelAssemblySecond
public import Michael.Ultra.GroundUltraGenericReady
public import Michael.Ultra.GroundUltraSelectionClosed

/-! # Closing the ultrafilter-extension hypothesis in the second compact scheme

The single-component theorem uses actual generics and finite old selectors.
Countability is external and is applied to the prefix model; no ambient
continuum hypothesis or countability of its internal ordinals is assumed. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u

theorem groundUltraReadyScheme.proved (N : Type u)
    [language.Structure N] [N ⊨ ZFC.theory] [Countable N] :
    groundUltraReadyScheme N := by
  intro w Ω L U P R t G ho hg hw h hsel _
  exact hg.ultra_ready_of_selection ho hw h hsel
    (fun _ _ _ hz hc => hg.ultra_selection ho hw h hz hc)

end Michael.Internal
