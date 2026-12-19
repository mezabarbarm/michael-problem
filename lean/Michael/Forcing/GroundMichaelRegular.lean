module

public import Michael.Forcing.GroundMichaelWords

/-! # Closed singletons and a clopen neighbourhood base

The two explicit conditions below imply regular T1, with no reliance on
an external topology on the (possibly countable) set of model elements. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {B w K F T U V A C a b e g f n m S P X D i j k l s t x y z u r d : M}

def groundClosedSingletons (X T : M) : Prop :=
  ∀ x, belongs x X → ∃ V, belongs V T ∧ ∀ y, belongs y V ↔ belongs y X ∧ y ≠ x

def groundClopenBase (X T : M) : Prop :=
  ∀ U, belongs U T → ∀ x, belongs x U →
    ∃ V W, belongs V T ∧ belongs W T ∧ belongs x V ∧ isSubset V U ∧
      ∀ y, belongs y W ↔ belongs y X ∧ ¬belongs y V

theorem groundWordTopology.t1 (ht : groundWordTopology X w T)
    (hw : omegaSet w) (hx : groundWordSet X w) : groundClosedSingletons X T := by
  intro x hX
  obtain ⟨V,hV⟩ := ground_separate X (notQ (sameF 1 0)) ![x]
  simp only [notQ,BoundedFormula.realize_not,realize_same] at hV
  have hv (y : M) : belongs y V ↔ belongs y X ∧ y ≠ x := hV y
  refine ⟨V,(ht V).mpr ⟨fun y hy => ((hv y).mp hy).1,?_⟩,hv⟩
  intro t j _ hj _
  obtain ⟨l,_,hl⟩ := hx x hX
  by_cases h : belongs j l
  · obtain ⟨b,hb,hjb,_⟩ := hl.2 _ h
    refine ⟨b,hb,?_⟩
    rintro y hy ⟨_,u,hyu,hbu⟩
    apply (hv y).mpr
    refine ⟨hy,?_⟩
    rintro rfl
    exact ground_not_self u ((hl.single h hjb hyu) ▸ hbu)
  · obtain ⟨b,hb,_⟩ := hw.1.1
    refine ⟨b,hb,?_⟩
    rintro y hy ⟨_,u,hyu,_⟩
    apply (hv y).mpr
    refine ⟨hy,?_⟩
    rintro rfl
    exact h ((show functionOn _ l from ⟨w,hl⟩).domain hyu)

private theorem cut_complement (ht : groundWordTopology X w T)
    (hw : omegaSet w) (hx : groundWordSet X w)
    (hi : belongs i w) (hs : functionGraph s i w)
    (hv : ∀ x, belongs x V ↔ belongs x X ∧ (x = s ∨ groundAfterCut s i m x)) :
    ∃ W, belongs W T ∧ ∀ y, belongs y W ↔ belongs y X ∧ ¬belongs y V := by
  obtain ⟨W,hW⟩ := ground_separate X (notQ (belongsF 1 0)) ![V]
  simp only [notQ,BoundedFormula.realize_not,realize_belongs] at hW
  have he (y : M) : belongs y W ↔ belongs y X ∧ ¬belongs y V := hW y
  refine ⟨W,(ht W).mpr ⟨fun y hy => ((he y).mp hy).1,?_⟩,he⟩
  intro t j htw hj htj
  obtain ⟨htX,htV⟩ := (he t).mp htw
  have out (h : t = s ∨ groundAfterCut s i m t) : False := htV ((hv t).mpr ⟨htX,h⟩)
  by_cases h : belongs j i
  · obtain ⟨b,hb,hjb,_⟩ := hs.2 _ h
    refine ⟨b,hb,?_⟩
    rintro y hy ⟨_,u,hyu,hbu⟩
    apply (he y).mpr
    refine ⟨hy,?_⟩
    intro hyv
    obtain ⟨l,_,hl⟩ := hx y hy
    have hsy : isSubset s y := by
      rcases ((hv _).mp hyv).2 with e | h
      · exact e.symm ▸ (show isSubset s s from fun _ => id)
      · exact h.1
    have eq := (show functionOn y l from ⟨w,hl⟩).single (hjb.mono hsy) hyu
    exact ground_not_self u (eq ▸ hbu)
  obtain ⟨b,hb,_⟩ := hw.1.1
  refine ⟨b,hb,?_⟩
  rintro y hy ⟨hty,u,hyu,_⟩
  apply (he y).mpr
  refine ⟨hy,?_⟩
  intro hyv
  obtain ⟨l,_,hl⟩ := hx y hy
  have fy : functionOn y l := ⟨w,hl⟩
  have rty : groundRestriction t y j := ⟨⟨w,htj⟩,hty⟩
  rcases ((hv y).mp hyv).2 with e | ⟨hsy,c,hyc,hmc⟩
  · subst y
    exact h ((show functionOn s i from ⟨w,hs⟩).domain hyu)
  · have rsy : groundRestriction s y i := ⟨⟨w,hs⟩,hsy⟩
    rcases ground_ordinal_compare (hw.member_ordinal hj) (hw.member_ordinal hi) with e|e|e
    · exact h e
    · subst j
      exact out (.inl (rty.unique fy rsy))
    apply out
    refine .inr ⟨?_,c,(rty.at_iff fy e c).mpr hyc,hmc⟩
    intro p hp
    obtain ⟨a,ha,v,_,hpv⟩ := hs.1 p hp
    exact (graphAt_iff hpv t).mp ((rty.at_iff fy ((hw.member_ordinal hj).1 i e a ha) v).mpr
      ⟨p,hsy p hp,hpv⟩)

theorem groundWordTopology.clopen_base (ht : groundWordTopology X w T)
    (hw : omegaSet w) (hx : groundWordSet X w) : groundClopenBase X T := by
  intro U hu x hxu
  have hU := (ht U).mp hu
  have hxX := hU.1 x hxu
  obtain ⟨i,hi,hxi⟩ := hx x hxX
  rcases hi with e | hi
  · subst i
    obtain ⟨V,hv,hV⟩ := ht.isolated hxX hxi
    obtain ⟨W,hw',hW⟩ := ht.t1 hw hx x hxX
    refine ⟨V,W,hv,hw',(hV x).mpr rfl,fun y hy => ((hV y).mp hy).symm ▸ hxu,?_⟩
    intro y
    rw [hW y,hV y]
  · obtain ⟨m,hm,hmU⟩ := hU.2 x i hxu hi hxi
    obtain ⟨V,hv,hV⟩ := ht.basic hxi hm
    obtain ⟨W,hw',hW⟩ := cut_complement ht hw hx hi hxi hV
    refine ⟨V,W,hv,hw',(hV x).mpr ⟨hxX,.inl rfl⟩,?_,hW⟩
    intro y hy
    obtain ⟨hyX,e|h⟩ := (hV _).mp hy
    · exact e.symm ▸ hxu
    · exact hmU y hyX h

end Michael.Internal
