module

public import Michael.Forcing.GroundNameOperations
import all BooleanValuedAnalysis.SetTheory.ZF.BasicAxioms

/-!
# Empty set, pairing and union in the generic extension

The witnesses are values of names constructed in the prescribed ground
structure. Their membership descriptions use active entries of names.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.GroundGeneric

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t : M} {G : Set M}
variable (hg : GroundGeneric P R G) (ho : preorderOn P R)

include hg ho

theorem empty_set : ∃ e : hg.Extension ho, isEmptySet e := by
  obtain ⟨e,he,he'⟩ := ground_empty_name P
  refine ⟨hg.interpret ho ⟨e,he⟩,fun z hz => ?_⟩
  obtain ⟨s,_,w,hw,_⟩ := (hg.belongs_iff_entry ho z ⟨e,he⟩).mp hz
  obtain ⟨a,ha,_⟩ := hw
  exact he' a ha

theorem pair_set (h : forcingOrder P R t) (u v : hg.Extension ho) :
    ∃ d : hg.Extension ho, doubleton d u v := by
  obtain ⟨x,rfl⟩ := hg.interpret_surjective ho u
  obtain ⟨y,rfl⟩ := hg.interpret_surjective ho v
  obtain ⟨d,hd,hd'⟩ := ground_pair_name x.property y.property h.2.2.2.1
  refine ⟨hg.interpret ho ⟨d,hd⟩,fun w => ?_⟩
  rw [hg.belongs_iff_entry ho w ⟨d,hd⟩]
  constructor
  · rintro ⟨s,_,z,hz,hw⟩
    rcases ((hd' z s).mp hz).1 with hzx | hzy
    · have he : (⟨z,hd.child hz⟩ : GroundName P) = x := Subtype.ext hzx
      exact .inl (hw.trans (congrArg (hg.interpret ho) he))
    · have he : (⟨z,hd.child hz⟩ : GroundName P) = y := Subtype.ext hzy
      exact .inr (hw.trans (congrArg (hg.interpret ho) he))
  · rintro (rfl|rfl)
    · exact ⟨t,hg.top_mem h,x.val,(hd' x.val t).mpr ⟨.inl rfl,rfl⟩,rfl⟩
    · exact ⟨t,hg.top_mem h,y.val,(hd' y.val t).mpr ⟨.inr rfl,rfl⟩,rfl⟩

theorem union_set (u : hg.Extension ho) :
    ∃ d : hg.Extension ho, ∀ w, belongs w d ↔ ∃ v, belongs v u ∧ belongs w v := by
  obtain ⟨x,rfl⟩ := hg.interpret_surjective ho u
  obtain ⟨d,hd,hd'⟩ := ground_union_name ho x.property
  refine ⟨hg.interpret ho ⟨d,hd⟩,fun w => ?_⟩
  rw [hg.belongs_iff_entry ho w ⟨d,hd⟩]
  constructor
  · rintro ⟨p,hp,z,hz,hw⟩
    obtain ⟨y,s,q,hxy,hyz,hps,hpq⟩ := (hd' z p).mp hz
    let yn : GroundName P := ⟨y,x.property.child hxy⟩
    refine ⟨hg.interpret ho yn,?_,?_⟩
    · exact (hg.belongs_iff_entry ho _ x).mpr ⟨s,hg.upward hp hps,y,hxy,rfl⟩
    · exact (hg.belongs_iff_entry ho w yn).mpr ⟨q,hg.upward hp hpq,z,hyz,hw⟩
  · rintro ⟨v,hv,hw⟩
    obtain ⟨s,hs,y,hxy,rfl⟩ := (hg.belongs_iff_entry ho v x).mp hv
    obtain ⟨q,hq,z,hyz,hw⟩ :=
      (hg.belongs_iff_entry ho w ⟨y,x.property.child hxy⟩).mp hw
    obtain ⟨p,hp,hps,hpq⟩ := hg.directed hs hq
    exact ⟨p,hp,z,(hd' z p).mpr ⟨y,s,q,hxy,hyz,hps,hpq⟩,hw⟩

theorem empty_axiom : hg.Extension ho ⊨ ZF.emptySet := by
  change (exQ (isEmptySetF 0)).Realize (default : Empty → hg.Extension ho) default
  simp only [exQ, BoundedFormula.realize_ex, realize_isEmptySet]
  exact hg.empty_set ho

theorem pairing_axiom (h : forcingOrder P R t) : hg.Extension ho ⊨ ZF.pairing := by
  change (allQ (allQ (exQ (doubletonF 2 0 1)))).Realize
    (default : Empty → hg.Extension ho) default
  simp only [allQ, exQ, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    realize_doubleton]
  exact hg.pair_set ho h

theorem union_axiom : hg.Extension ho ⊨ ZF.union := by
  change (allQ (exQ (allQ (iffQ (belongsF 2 1)
    (exQ (belongsF 3 0 ⊓ belongsF 2 3)))))).Realize
      (default : Empty → hg.Extension ho) default
  simp only [allQ, exQ, iffQ, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs]
  exact hg.union_set ho

end Michael.Internal.GroundGeneric
