module

public import Michael.First.GroundLabelProper
public import Michael.Forcing.GroundProperOps
public import Michael.Forcing.GroundPreservation

/-!
# Master supply, capture and cardinal preservation for the first component

Properness and countable capture require no continuum hypothesis. Only
the bound for antichains below the second uncountable ordinal uses CH.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {w A d X D R K B : M}

theorem groundLabelOrder.masters (h : groundLabelOrder w A d X D R) :
    groundMasterSupply D R w :=
  h.proper.masters h.1.1

theorem groundLabelOrder.capture (h : groundLabelOrder w A d X D R) (hk : groundHartogs w K) :
    groundCountableCapture D R w K :=
  h.proper.capture h.order.preorder h.1.1 hk

theorem groundLabelOrder.preserves (h : groundLabelOrder w A d X D R)
    (hk : groundHartogs w K) (hb : powerSet B w) (he : embeds B K) :
    groundCardinalPreservation D R X :=
  h.order.preserves_of_capture h.1.1 hk
    (fun _ ha => embeds.of_subset ha.1 (h.small hb he)) (h.capture hk)

omit [M ⊨ ZFC.theory] in
theorem ground_ch_label_preservation (hz : M ⊨ zfcCH) :
    ∃ w B K κ I C A d X D R : M, groundIndexSystem w B K κ I C ∧
      groundLabelOrder w A d X D R ∧ forcingOrder D R X ∧ separativeOn D R ∧
      embeds D K ∧ groundProper D R w ∧ groundCountableCapture D R w K ∧
      groundCardinalPreservation D R X := by
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp hz).1
  obtain ⟨w,B,K,κ,I,C,A,d,X,D,R,hi,h,ho,he⟩ := ground_ch_label_order hz
  exact ⟨w,B,K,κ,I,C,A,d,X,D,R,hi,h,ho,h.separative,he,h.proper,h.capture hi.first,
    h.preserves hi.first hi.powers hi.intoFirst⟩

end Michael.Internal
