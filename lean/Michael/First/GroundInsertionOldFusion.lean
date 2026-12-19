module

public import Michael.First.GroundInsertionOldDigit

/-! # A single old majorant on the entire stronger condition

Collect the coordinatewise bounds by internal uniformization, then
pass to the closed hull by reading the k-th digit at length k+1.
Thus only the elementary binary omission property is needed of the
old width in order to obtain the generic list bound. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

variable [M ⊨ ZFC.theory]
variable {w A I d X D R S J L F E x P v i j k s t y f C Q b m : M}

theorem groundLabelRun.root_bound (h : groundLabelRun w A d X D D E S J L F)
    (hb : groundAddressRows w I d F) (hx : belongs x S) (ht : groundLabelTag x P v i)
    (hi : isEmptySet i) (hq : groundLabelCone w X F x Q) :
    ∃ r, functionGraph r w w ∧ ∀ y, belongs y Q → groundAddressBound I d r y := by
  let φ : Code 7 := belongsF 6 0 ⊓ impQ (exQ (graphAtF 1 7 5 ⊓ groundAddressPassesF 2 7))
    (groundAddressDigitF 3 4 5 6)
  obtain ⟨r,hr,he⟩ := ground_uniformize w φ ![w,d,I,F,x] (by
    intro k hk
    simp only [φ,exQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      BoundedFormula.realize_imp,realize_belongs,realize_graphAt,realize_groundAddressPasses,
      realize_groundAddressDigit]
    change ∃ m, belongs m w ∧ ((∃ s, graphAt d s k ∧ groundAddressPasses I s) →
      groundAddressDigit F x k m)
    by_cases hsk : ∃ s, graphAt d s k ∧ groundAddressPasses I s
    · obtain ⟨s,hsk,hs⟩ := hsk
      obtain ⟨m,hm,hg⟩ := h.root_digit hb hx ht hi hsk hs
      exact ⟨m,hm,fun _ => hg⟩
    · exact ⟨k,hk,fun hl => (hsk hl).elim⟩)
  simp only [φ,exQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,realize_belongs,realize_graphAt,realize_groundAddressPasses,
    realize_groundAddressDigit] at he
  change ∀ k m, graphAt r k m → belongs m w ∧
    ((∃ s, graphAt d s k ∧ groundAddressPasses I s) → groundAddressDigit F x k m) at he
  refine ⟨r,hr.bounded_by (fun k m hm => (he k m hm).1),?_⟩
  intro y hy s k hsk hs a m ha hm
  obtain ⟨U,hu,hull⟩ := hq
  have hlim := (hull y).mp hy
  have hk := h.space.index.1.value (h.space.indexDomain.domain hsk) hsk
  obtain ⟨l,hl,hkl⟩ := h.space.1.1.2 k hk
  obtain ⟨p,hp,hpy⟩ := groundFiniteSequence.restrict (h.space.label hlim.1)
    (h.space.1.transitive _ hl) hl
  obtain ⟨z,hz,hpz⟩ := hlim.2 p hp hpy.2
  have hpa := (hpy.at_iff ⟨w,h.space.label hlim.1⟩ ((hkl _).mpr (.inr rfl)) a).mpr ha
  exact (he k m hm).2 ⟨s,hsk,hs⟩ U hu z a hz (hpa.mono hpz)

theorem groundLabelOrder.address_refinement (H : groundLabelOrder w A d X D R)
    (hI : groundAddressOmission A I) (hp : belongs P D) :
    ∃ Q r, graphAt R Q P ∧ functionGraph r w w ∧ ∀ y, belongs y Q → groundAddressBound I d r y := by
  obtain ⟨E,S,J,L,F,h,hb⟩ := H.address_run hI
  obtain ⟨x,e,hx,he,ht⟩ := h.root hp hp
  obtain ⟨Q,hq⟩ := h.cone hx
  obtain ⟨r,hr,hbound⟩ := h.root_bound hb hx ht he hq
  exact ⟨Q,r,(H.2.2.at_iff Q P).mpr
    ⟨(H.2.1 Q).mpr (h.condition hx hq),hp,h.cone_below hx ht hq⟩,hr,hbound⟩

theorem groundLabelOrder.address_dense (H : groundLabelOrder w A d X D R)
    (h : ∀ I, groundAddressLists w A f I → groundAddressOmission A I) :
    groundAddressDense w A d D R f :=
  fun I hI _ hp => H.address_refinement (h I hI) hp

theorem GroundGeneric.labelListBound_of_omission [Countable M] {G : Set M}
    (hg : GroundGeneric D R G) (H : groundLabelOrder w A d X D R)
    (hf : groundWidth w f) (h : ∀ I, groundAddressLists w A f I → groundAddressOmission A I)
    (a : M) : hg.labelListBound H a :=
  hg.labelListBound_of_address_dense H hf (H.address_dense h) a

end Michael.Internal
