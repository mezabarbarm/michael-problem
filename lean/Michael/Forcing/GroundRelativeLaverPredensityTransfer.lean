module

public import Michael.Forcing.GroundRelativeLaverPredensitySelect

/-! # Transport a demand with its tag, not only its range, across a cut. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {σ τ F i j q : M}

theorem groundRestriction.supported_of_gap (h : groundRestriction p q i)
    (hq : functionOn q j) (hs : groundSupported p U)
    (hg : ∀ d, belongs d j → ¬belongs d i → belongs d U) : groundSupported q U := by
  rintro d ⟨x,hx,hn⟩
  by_cases hd : belongs d i
  · exact hs d ⟨x,(h.at_iff hq hd x).mpr hx,hn⟩
  · exact hg d (hq.domain hx) hd

theorem groundLocalAdvance.transport
    (h₁ : groundLocalAdvance P R Q Z π U)
    (ho : preorderOn P R) (hz : preorderOn Q Z)
    (hπ : GroundProjection π Q Z P R) (hσ : GroundProjection σ S L Q Z)
    (hc' : ∀ x y a, graphAt σ x y → graphAt τ x a → graphAt π y a)
    (hu : ∀ x y, belongs x U → graphAt σ x y → belongs y U)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (hf : groundLocalRequest R S τ U p F) :
    ∃ q W V, graphAt π q p ∧ groundMasterOn Q Z U q ∧ isSubset W S ∧ isSubset W U ∧
      groundProjectedPredense Z σ W q ∧ groundThread Q Z σ W V ∧
      (∀ x, belongs x W → ∃ c, graphAt F c x) ∧
      ∀ d x a, graphAt Z d q → graphAt V d x → graphAt π d a →
        ∃ c, graphAt R a c ∧ graphAt F c x := by
  obtain ⟨D,hD⟩ := groundLocalRequest.relation P Q
    (exQ (graphAtF 0 2 4 ⊓ graphAtF 1 4 3)) ![F,σ]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hD
  have hd : ∀ a y, graphAt D a y ↔ belongs a P ∧ belongs y Q ∧
      ∃ x, graphAt F a x ∧ graphAt σ x y := hD
  obtain ⟨q,hqp,hq,hfirst⟩ := h₁ p hp hm D (by
    constructor
    · intro a y hay
      obtain ⟨_,hy,x,hax,hxy⟩ := (hd a y).mp hay
      obtain ⟨hxu,_,c,hxc,hac⟩ := hf.1 a x hax
      exact ⟨hu x y hxu hxy,hy,c,hc' x y c hxy hxc,hac⟩
    · intro a hap
      obtain ⟨d,x,hda,hdx⟩ := hf.2 a hap
      obtain ⟨y,hy,hxy,_⟩ := hσ.graph.2 x (hf.1 d x hdx).2.1
      exact ⟨d,y,hda,(hd d y).mpr ⟨(ho.2.1 _ _ hda).1,hy,x,hdx,hxy⟩⟩)
  obtain ⟨E,hE⟩ := groundLocalRequest.relation Q S
    (exQ (graphAtF 0 6 7 ⊓ graphAtF 1 5 7) ⊓
     exQ (graphAtF 2 5 7 ⊓ exQ (graphAtF 3 7 8 ⊓ graphAtF 4 8 6))) ![σ,Z,π,R,F]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hE
  have he : ∀ d x, graphAt E d x ↔ belongs d Q ∧ belongs x S ∧
      (∃ y, graphAt σ x y ∧ graphAt Z d y) ∧
      ∃ a, graphAt π d a ∧ ∃ c, graphAt R a c ∧ graphAt F c x := hE
  have hreq : groundLocalRequest Z S σ U q E := by
    constructor
    · intro d x hdx
      obtain ⟨_,hx,hy,_,_,c,_,hcx⟩ := (he d x).mp hdx
      exact ⟨(hf.1 c x hcx).1,hx,hy⟩
    · intro t htq
      obtain ⟨d,a,c,y,hdt,hda,hac,hcy,hdy⟩ := hfirst t htq
      obtain ⟨_,_,x,hcx,hxy⟩ := (hd c y).mp hcy
      exact ⟨d,x,hdt,(he d x).mpr
        ⟨(hz.2.1 _ _ hdt).1,(hf.1 c x hcx).2.1,⟨y,hxy,hdy⟩,a,hda,c,hac,hcx⟩⟩
  obtain ⟨W,V,hw,hws,hwu,hpred,ht,hc⟩ := hreq.thread hz
  refine ⟨q,W,V,hqp,hq,hws,hwu,hpred,ht,?_,?_⟩
  · intro x hx
    obtain ⟨d,hdx⟩ := (hw x).mp hx
    obtain ⟨_,_,_,_,_,c,_,hcx⟩ := (he d x).mp hdx
    exact ⟨c,hcx⟩
  · intro d x a hdq hdx hda
    obtain ⟨e,hde,hex⟩ := hc d x hdq hdx
    obtain ⟨_,_,_,a',hea,c,hac,hcx⟩ := (he e x).mp hex
    exact ⟨c,ho.2.2 _ _ _ (hπ.mono hda hea hde) hac,hcx⟩

end Michael.Internal
