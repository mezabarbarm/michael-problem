module

public import Michael.First.GroundInsertionOldWidth

/-! # Eliminating the old list bound from the first component

Every old list at the width supplied by address_width misses an
extension of any given word: diagonalize at distinct free positions
assigned to the listed words by the injection witnessing the width.
Combining omission, internal fusion, packet capture and the parity
coding proves the first-component list bound with no extra hypothesis.
The relative Laver property of a later forcing is a separate issue. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

variable [M ⊨ ZFC.theory]
variable {w A I d X D R S J L F E x P v i j k s t y f C Q b m : M}

theorem groundLabelSpace.omitting_width (h : groundLabelSpace w A d X) :
    ∃ f, groundWidth w f ∧ ∀ I, groundAddressLists w A f I → groundAddressOmission A I := by
  have hw := h.1
  obtain ⟨L,hL⟩ := ground_doubling hw
  obtain ⟨E,hE⟩ := ground_pair_family hw hL
  obtain ⟨f,hf,hcode⟩ := hE.address_width hw hL
  refine ⟨f,hf,?_⟩
  intro I hI u hu
  obtain ⟨e,o,B,he,ho,hB,hA⟩ := h.2.1
  have hne : e ≠ o := fun heq => he e (heq.symm ▸ (ho e).mpr (.inr rfl))
  obtain ⟨t,ht,hu'⟩ := (hA u).mp hu
  obtain ⟨p,hp,htp⟩ := hw.1.2 _ ht
  obtain ⟨i,hi,_⟩ := hE.value_existsUnique ht hp
  have hiw := hE.value_mem hi
  obtain ⟨V,hV,_⟩ := hI.1.1.entry hiw
  obtain ⟨c,hc,hcinj⟩ := hI.1.2 i V hV _ (hcode t p i ht htp hi)
  have hc' : functionOn c V := ⟨p,hc⟩
  have hti := (hE.address_order hw hL ht hp _ hi).1
  have free (y j q : M) (hyj : graphAt c y j) (hjq : groundPairValue E t j q) :
      belongs t q ∧ belongs q i := by
    have hj := hc.value (hc'.domain hyj) hyj
    exact ⟨(hE.address_order hw hL ht (hw.transitive p hp j hj) q hjq).1,
      (hE.address_order hw hL ht hp i hi).2 j q hj hjq⟩
  let φ : Code 7 := belongsF 6 0 ⊓ (impQ (belongsF 5 1) (graphAtF 2 5 6) ⊓
    allQ (allQ (impQ (graphAtF 3 7 8) (impQ (groundPairValueF 4 1 8 5)
      (notQ (graphAtF 7 5 6))))))
  let pred := fun q b => belongs b B ∧ (belongs q t → graphAt u q b) ∧
    ∀ y j, graphAt c y j → groundPairValue E t j q → ¬graphAt y q b
  have eq (q b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![B,t,u,c,E] q) b) ↔ pred q b := by
    simp only [φ,pred,allQ,impQ,notQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_not,realize_belongs,realize_graphAt,
      realize_groundPairValue]
    rfl
  obtain ⟨s,hs,h⟩ := ground_uniformize i φ ![B,t,u,c,E] (by
    intro q hq
    by_cases hqt : belongs q t
    · obtain ⟨b,hb,hqb,_⟩ := hu'.2 _ hqt
      refine ⟨b,(eq _ _).mpr ⟨hb,fun _ => hqb,?_⟩⟩
      intro y j hyj hjq
      exact (ground_not_self t ((hw.member_ordinal ht).1 _ hqt _ (free _ _ _ hyj hjq).1)).elim
    by_cases hex : ∃ y j, graphAt c y j ∧ groundPairValue E t j q ∧ graphAt y q e
    · obtain ⟨y,j,hyj,hjq,hye⟩ := hex
      refine ⟨o,(eq _ _).mpr ⟨(hB _).mpr (.inr rfl),fun h => (hqt h).elim,?_⟩⟩
      intro z l hzl hlq hzo
      have hj := hw.transitive _ hp _ (hc.value (hc'.domain hyj) hyj)
      have hl := hw.transitive _ hp _ (hc.value (hc'.domain hzl) hzl)
      have hjl := (hE.injective hw hL ht ht hj hl hjq hlq).2
      subst l
      obtain rfl := hcinj _ _ _ ⟨hyj,hzl⟩
      exact hne ((hI.2 _ _ hV _ (hc'.domain hyj)).2.single hye hzo)
    · exact ⟨e,(eq _ _).mpr ⟨(hB _).mpr (.inl rfl),fun h => (hqt h).elim,
        fun y j hyj hjq hye => hex ⟨y,j,hyj,hjq,hye⟩⟩⟩)
  simp only [eq] at h
  have hsf : functionGraph s i B := hs.bounded_by (fun q b hb => (h q b hb).1)
  refine ⟨s,(hA s).mpr ⟨i,hiw,hsf⟩,?_,?_⟩
  · intro a ha
    obtain ⟨q,hq,b,_,hab⟩ := hu'.1 _ ha
    obtain ⟨b',hb',_⟩ := hs.entry ((hw.member_ordinal hiw).1 _ hti _ hq)
    have hbb' := hu'.single hq ⟨a,ha,hab⟩ ((h _ _ hb').2.1 hq)
    subst b'
    exact (graphAt_iff hab s).mp hb'
  · intro hpass
    have hsV := hpass i V s hV ⟨hs,fun _ h => h⟩
    obtain ⟨j,hj,hsj,_⟩ := hc.2 _ hsV
    obtain ⟨q,hq,_⟩ := hE.value_existsUnique ht (hw.transitive _ hp _ hj)
    obtain ⟨b,hb,_⟩ := hs.entry (free _ _ _ hsj hq).2
    exact (h _ _ hb).2.2 s j hsj hq hb

/-- In a countable ground model, every generic for the label order
satisfies the old list bound for the concrete parity output map. -/
theorem GroundGeneric.labelListBound_proved [Countable M] {G : Set M}
    (hg : GroundGeneric D R G) (H : groundLabelOrder w A d X D R) (a : M) :
    hg.labelListBound H a := by
  obtain ⟨f,hf,h⟩ := H.1.omitting_width
  exact hg.labelListBound_of_omission H hf h a


namespace GroundProjection

variable [Countable M] {a : M} {G : Set M}
    (π : GroundProjection L P R D J) (ho : forcingOrder P R t) (hg : GroundGeneric P R G)

include π in
/-- The compact conclusion after the second forcing, requiring only
its relative Laver property in addition to the forcing data. -/
theorem insertion_compact_of_relative_laver (H : groundLabelOrder w A d X D J)
    (hl : groundRelativeLaver H.order R L w)
    (ha : functionGraph a w w) {B : hg.Extension ho.preorder}
    (hB : baireSpace B (hg.embed ho w)) :
    ∃ E, isSubset E B ∧ baireCompact E B (hg.embed ho w) ∧ (∃ f, belongs f E) ∧
      (∀ f, belongs f E → ∀ m, belongs m (hg.embed ho w) →
        ∃ g, belongs g E ∧ samePrefix f g m ∧ g ≠ f) ∧
      (∀ f, belongs f E → ∀ i, belongs i (hg.embed ho w) →
        groundLabelBelow (hg.embed ho a) i f i) ∧
      (∀ Z, groundInsertionFamily w a Z → ∃ z, belongs z Z ∧ functionGraph z w w ∧
        groundUltraMono z ∧ ∃ f, belongs f E ∧ groundEventuallyLE (hg.embed ho z) f (hg.embed ho w)) ∧
      (∀ x, belongs x E → ∃ h, functionGraph h w w ∧
        ∀ i, belongs i (hg.embed ho w) → groundLabelBelow x i (hg.embed ho h) i) :=
  π.insertion_compact_bounded ho hg H hl ((hg.project ho.preorder π).labelListBound_proved H a) ha hB

end GroundProjection
end Michael.Internal
