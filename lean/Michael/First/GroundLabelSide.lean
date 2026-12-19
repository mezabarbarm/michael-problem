module

public import Michael.First.GroundLabelTestRules
public import Michael.Forcing.GroundUniformize

/-!
# Reserving an address while preserving a finite list of tests

Extend the requested address beyond the lengths of all the addresses
on the list. Each of these can then be extended by one bit opposite to
the corresponding bit of the reserved address.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w A d X v t u a r s i k m P : M}

theorem groundLabelSpace.length_bound (h : groundLabelSpace w A d X)
    (hv : groundFiniteSequence v A w) :
    ∃ l, belongs l w ∧ ∀ i a, graphAt v i a → ∀ m, functionOn a m → belongs m l := by
  obtain ⟨k,hk,hv⟩ := hv
  have hf : functionOn v k := ⟨A,hv⟩
  obtain ⟨f,hf',he⟩ := ground_definable_function k w
    (exQ (graphAtF 0 1 3 ⊓ functionOnF 3 2)) ![v]
    (fun i m => ∃ a, graphAt v i a ∧ functionOn a m)
    (fun _ _ => by
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_functionOn]
      rfl)
    (fun i hi => by
      obtain ⟨a,ha,hva,hu⟩ := hv.2 i hi
      obtain ⟨m,_,_,hm⟩ := h.address ha
      refine ⟨m,⟨a,hva,_,hm⟩,?_⟩
      rintro j ⟨b,hvb,_,hj⟩
      obtain rfl := hu b hvb
      exact hj.domain_unique hm)
    (fun i hi m hm => by
      obtain ⟨a,hva,_,ha⟩ := hm
      obtain ⟨j,hj,_,hj'⟩ := h.address (hv.value hi hva)
      exact hj'.domain_unique ha ▸ hj)
  obtain ⟨l,hl,hb⟩ := h.1.finite_values_bounded hk hf'
  exact ⟨l,hl,fun i a ha m hm => hb i m (hf.domain ha)
    ((he i (hf.domain ha) m).mpr ⟨a,ha,hm⟩)⟩

theorem groundLabelSpace.opposite (h : groundLabelSpace w A d X)
    (ha : belongs a A) (hm : functionOn r m)
    (hl : ∀ j, functionOn a j → belongs j m) :
    ∃ s, belongs s A ∧ isSubset a s ∧ groundLabelApart r s := by
  obtain ⟨e,o,B,he,ho,hB,hA⟩ := h.2.1
  obtain ⟨j,hj,hfa⟩ := (hA _).mp ha
  obtain ⟨x,hx,_⟩ := hm.entry (hl j ⟨B,hfa⟩)
  have hne : e ≠ o := fun heq => he e (heq.symm ▸ (ho e).mpr (.inr rfl))
  obtain ⟨b,hb,hbx⟩ : ∃ b, belongs b B ∧ b ≠ x := by
    by_cases h : e = x
    · exact ⟨o,(hB _).mpr (.inr rfl),h ▸ Ne.symm hne⟩
    · exact ⟨e,(hB _).mpr (.inl rfl),h⟩
  obtain ⟨j',s,hj',_,hs,has,hsb⟩ := groundFiniteSequence.append h.1 hj hfa hb
  have hfs : functionOn s j' := ⟨B,hs⟩
  exact ⟨s,(hA _).mpr ⟨j',hj',hs⟩,has,
    fun hrs => hbx (hfs.single hsb (hx.mono hrs)),
    fun hsr => hbx (hm.single (hsb.mono hsr) hx)⟩

theorem groundLabelRefines.independent (h : groundLabelSpace w A d X)
    (hv : functionGraph v k A) (ht : functionGraph t k A) (hr : groundLabelRefines t v)
    (hind : groundLabelIndependent v) : groundLabelIndependent t := by
  intro i a j b ha hb hij
  obtain ⟨x,hx,hxa⟩ := hr i a ha
  obtain ⟨y,hy,hyb⟩ := hr j b hb
  have hf : functionOn t k := ⟨A,ht⟩
  have hi := hf.domain ha
  have hj := hf.domain hb
  have hn := hind i x j y hx hy hij
  have aux {z : M} (hz : belongs z A) (hxz : isSubset x z) (hyz : isSubset y z) : False :=
    (h.nested (hv.value hi hx) (hv.value hj hy) hz hxz hyz).elim hn.1 hn.2
  exact ⟨fun hab => aux (ht.value hj hb) (fun z hz => hab z (hxa z hz)) hyb,
    fun hba => aux (ht.value hi ha) hxa (fun z hz => hba z (hyb z hz))⟩

/-- The reserved word r extends u. All the refined cylinders avoid r. -/
theorem groundLabelSpace.reserve (h : groundLabelSpace w A d X)
    (hu : belongs u A) (hk : belongs k w) (hv : functionGraph v k A)
    (hind : groundLabelIndependent v) :
    ∃ r t, belongs r A ∧ isSubset u r ∧ functionGraph t k A ∧ groundLabelRefines t v ∧
      groundLabelIndependent t ∧ ∀ i a, graphAt t i a → groundLabelApart r a := by
  obtain ⟨l,hl,hb⟩ := h.length_bound ⟨k,hk,hv⟩
  obtain ⟨j,hj,hju⟩ := h.address hu
  obtain ⟨m,hm,hjm,hlm⟩ := h.1.bound_step hj hl
  obtain ⟨_,r,⟨hr,hur,_⟩,hdr⟩ := h.mark hu hju hm hjm
  have hra := h.indexDomain.domain hdr
  let φ : Code 5 := (belongsF 4 0 ⊓ groundLabelApartF 1 4) ⊓
    exQ (graphAtF 2 3 5 ⊓ isSubsetF 5 4)
  have eq (i a : M) : φ.Realize default (Fin.snoc (Fin.snoc ![A,r,v] i) a) ↔
      (belongs a A ∧ groundLabelApart r a) ∧ ∃ x, graphAt v i x ∧ isSubset x a := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
      realize_groundLabelApart,realize_graphAt,realize_isSubset]
    rfl
  obtain ⟨t,ht,he⟩ := ground_uniformize k φ ![A,r,v] (by
    intro i hi
    obtain ⟨x,hx,hix,_⟩ := hv.2 i hi
    obtain ⟨a,ha,hxa,hap⟩ := h.opposite hx hr
      (fun n hn => (h.1.member_ordinal hm).1 l hlm n (hb i x hix n hn))
    exact ⟨a,(eq _ _).mpr ⟨⟨ha,hap⟩,x,hix,hxa⟩⟩)
  simp only [eq] at he
  obtain ⟨_,hf⟩ := ht
  have ht' := hf.restrict_range (fun i a hia => (he i a hia).1.1)
  have href : groundLabelRefines t v := fun i a ha => (he i a ha).2
  exact ⟨r,t,hra,hur,ht',href,href.independent h hv ht' hind,fun i a ha => (he i a ha).1.2⟩

theorem groundLabelSpace.add_reserved (h : groundLabelSpace w A d X)
    (hr : belongs r A) (hk : belongs k w) (ht : functionGraph t k A)
    (hi : groundLabelIndependent t) (ha : ∀ i a, graphAt t i a → groundLabelApart r a) :
    ∃ v, groundFiniteSequence v A w ∧ groundLabelIndependent v ∧ groundLabelPop w A v t r := by
  obtain ⟨j,v,hj,hs,hv,htv,hvr⟩ := groundFiniteSequence.append h.1 hk ht hr
  have ht' : groundRestriction t v k := ⟨⟨A,ht⟩,htv⟩
  have hf : functionOn v j := ⟨A,hv⟩
  refine ⟨v,⟨j,hj,hv⟩,?_,k,j,hj,hs,hv,ht',hvr⟩
  intro i x l y hx hy hil
  rcases (hs i).mp (hf.domain hx) with hi' | rfl
  · have htx := (ht'.at_iff hf hi' x).mpr hx
    rcases (hs l).mp (hf.domain hy) with hl' | rfl
    · exact hi i x l y htx ((ht'.at_iff hf hl' y).mpr hy) hil
    · obtain rfl := hf.single hy hvr
      exact ⟨(ha i x htx).2,(ha i x htx).1⟩
  · obtain rfl := hf.single hx hvr
    have hl := ((hs l).mp (hf.domain hy)).resolve_right (Ne.symm hil)
    exact ha l y ((ht'.at_iff hf hl y).mpr hy)

end Michael.Internal
