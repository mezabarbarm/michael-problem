module

public import Michael.First.GroundInsertionOldDense

/-! # Simultaneously reserving a word and bounding all surviving addresses

Every cylinder admits a smaller cylinder disjoint from the old address
tree. Refining the finite test a second time, after reserving the sparse
part, gives a bound at every surviving address, even on the initial
segments of the newly chosen words. A center is NOT itself a condition.
A fusion argument is still needed to pass from centers to conditions. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundAddressOmission (A I : M) : Prop :=
  ∀ u, belongs u A → ∃ s, belongs s A ∧ isSubset u s ∧ ¬groundAddressPasses I s

variable {w A I d X v P k s t : M}

theorem groundAddressPasses.down (hs : groundAddressPasses I s) (ht : isSubset t s) :
    groundAddressPasses I t := by
  intro i V u hV hu
  exact hs i V u hV ⟨hu.1,fun p hp => ht p (hu.2 p hp)⟩

variable [M ⊨ ZFC.theory]

theorem groundAddressOmission.refine (hI : groundAddressOmission A I)
    (ht : functionGraph t k A) : ∃ T, functionGraph T k A ∧
      groundLabelRefines T t ∧ ∀ a, groundAddressPasses I a → ¬ groundLabelInside T a := by
  let φ : Code 5 := (belongsF 4 0 ⊓ notQ (groundAddressPassesF 1 4)) ⊓
    exQ (graphAtF 2 3 5 ⊓ isSubsetF 5 4)
  have eq (i a : M) : φ.Realize default (Fin.snoc (Fin.snoc ![A,I,t] i) a) ↔
      (belongs a A ∧ ¬groundAddressPasses I a) ∧ ∃ x, graphAt t i x ∧ isSubset x a := by
    simp only [φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,realize_belongs,realize_groundAddressPasses,
      realize_graphAt,realize_isSubset]
    rfl
  obtain ⟨T,hT,h⟩ := ground_uniformize k φ ![A,I,t] (by
    intro i hi
    obtain ⟨x,hx,hix,_⟩ := ht.2 i hi
    obtain ⟨a,ha,hxa,hn⟩ := hI x hx
    exact ⟨a,(eq i a).mpr ⟨⟨ha,hn⟩,x,hix,hxa⟩⟩)
  simp only [eq] at h
  refine ⟨T,hT.bounded_by (fun i a ha => (h i a ha).1.1),fun i a ha => (h i a ha).2,?_⟩
  rintro a ha ⟨i,b,hb,hba⟩
  exact (h i b hb).1.2 (ha.down hba)

/-- The majorant r is uniform on the center C and all passing addresses.
The same C witnesses the original test and remains sparse. -/
theorem groundLabelCondition.center_bounded (h : groundLabelSpace w A d X)
    (hp : groundLabelCondition w A d X P) (hv : groundFiniteSequence v A w)
    (hi : groundLabelIndependent v) (hI : groundAddressOmission A I) :
    ∃ C r, groundLabelCenter w A d X v P C ∧ functionGraph r w w ∧
      ∀ y, belongs y C → groundAddressBound I d r y := by
  obtain ⟨k,hk,hv⟩ := hv
  obtain ⟨e,_,he⟩ := h.1.1.1
  obtain ⟨_,_,_,_,_,_,hA⟩ := h.2.1
  obtain ⟨r,t,hr,_,ht,href,hind,ha⟩ := h.reserve (hA.empty h.1 he) hk hv hi
  obtain ⟨T,hT,hTt,hout⟩ := hI.refine ht
  have hs : groundFiniteSequence T A w := ⟨k,hk,hT⟩
  have htest := hp.2.2.all h.1 hp.2.1 hs (hTt.independent h ht hT hind)
  obtain ⟨b,C,hb,hcp,hc,hb'⟩ := htest.bound h hs hp.1.1
  have hcx : isSubset C X := fun _ hy => hp.1.1 _ (hcp _ hy)
  have hc' := (hc.refines h hk hT ht hTt hcx).refines h hk ht hv href hcx
  refine ⟨C,b,⟨hcp,hc',groundLabelSparse.of_limited h hr hb ?_⟩,h.label hb,?_⟩
  · intro y hy s l hsl hrs
    apply hTt.outside (hb' y hy) s l hsl
    rintro ⟨i,u,hu,hus⟩
    have hua := ht.value (functionOn.domain (f := t) (A := k) ⟨A,ht⟩ hu) hu
    exact (h.nested hr hua (h.indexDomain.domain hsl) hrs hus).elim (ha i u hu).1 (ha i u hu).2
  · intro y hy s l hsl hs
    exact hb' y hy s l hsl (hout s hs)

end Michael.Internal
