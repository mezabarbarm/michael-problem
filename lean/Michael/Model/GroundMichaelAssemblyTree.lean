module

public import Michael.Model.GroundMichaelAssemblyChecked
public import Michael.Forcing.GroundCompactClosed
public import Michael.Forcing.GroundCompactCoordinates

/-! # Transfer of arbitrary compact sets between extensions with the same reals -/
@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M N D : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  [language.Structure N] [N ⊨ ZFC.theory] [language.Structure D] [D ⊨ ZFC.theory]

variable {e : M → N} {a : M → D} {w U m s : M} {T K Y C z : N} {V B E x v : D}



set_option maxHeartbeats 700000 in
theorem GroundTailTrace.checked_compact (tr : GroundTailTrace e a) (back : GroundTailTrace a e)
    (c : GroundTailCheck e w) (k : GroundTailCheck a w) (hw : omegaSet w)
    (hU : groundSequences (e U) (e w) (e w))
    (hC : baireSpace C (e w)) (hB : baireSpace B (a w))
    (hsub : isSubset K C) (hc : baireCompact K C (e w)) :
    ∃ E, isSubset E B ∧ baireCompact E B (a w) ∧
      (∀ x, belongs x K → ∃ y, belongs y E ∧ groundCheckedReal e a w x y) ∧
      (∀ y, belongs y E → ∃ x, belongs x K ∧ groundCheckedReal e a w x y) := by
  obtain ⟨T,hT⟩ := ground_separate (e U) (exQ (belongsF 2 0 ⊓ isSubsetF 1 2)) ![K]
  have ht : groundCanonicalTree (e U) K T := by
    intro s
    simp only [hT,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_isSubset]
    rfl
  have hK : groundBranches K C (e w) T := by
    intro f
    constructor
    · intro hf
      refine ⟨hsub f hf,fun m hm => ?_⟩
      obtain ⟨s,hs,hsf⟩ := ground_real_initial c.omega ((hC f).mp (hsub f hf)) hm
      exact ⟨s,(ht s).mpr ⟨(hU s).mpr ⟨m,hm,hs⟩,f,hf,hsf⟩,hs,hsf⟩
    · rintro ⟨hf,hbranch⟩
      apply hc.closed c.omega hC hsub f hf
      intro m hm
      obtain ⟨s,hst,hs,hsf⟩ := hbranch m hm
      obtain ⟨_,g,hg,hsg⟩ := (ht s).mp hst
      have hr : groundRestriction s f m := ⟨⟨_,hs⟩,hsf⟩
      exact ⟨g,hg,hr.same ⟨hr.1,hsg⟩ ⟨_,(hC f).mp hf⟩
        ⟨_,(hC g).mp (hsub g hg)⟩⟩
  obtain ⟨V,hV,he⟩ := tr U T
  have tt : groundCheckedTrace e a U T V := ⟨fun _ hx => ((ht _).mp hx).1,hV,he⟩
  have tt' : groundCheckedTrace a e U V T := ⟨hV,tt.1,fun i hi => (he i hi).symm⟩
  obtain ⟨E,hE,_⟩ := ground_branches B (a w) V
  have hEB : isSubset E B := fun _ hy => ((hE _).mp hy).1
  have hbwd : ∀ y, belongs y E → ∃ x, belongs x K ∧ groundCheckedReal e a w x y := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := tt'.lift_branch k c back hw hB hC hE hK hy
    exact ⟨x,hx,(hC _).mp (hsub x hx),(hB _).mp (hEB y hy),fun i hi j hj => (hxy i hi j hj).symm⟩
  refine ⟨E,hEB,hE.closed.compact k.omega hB hEB ?_,?_,hbwd⟩
  · intro i hi
    obtain ⟨i,hi0,rfl⟩ := (k.members _ _).mp hi
    obtain ⟨A,hAf,hbound⟩ := hc.coordinateFinite c.omega hC hsub _ ((c.mem _ _).mpr hi0)
    obtain ⟨A',hA'⟩ := ground_separate A (belongsF 1 0) ![e w]
    simp only [realize_belongs] at hA'
    obtain ⟨S,rfl,hS,_⟩ := c.oldFin (Y:=A') (A:=w)
      (hAf.of_subset (fun t ht => ((hA' t).mp ht).1)) (fun t ht => ((hA' t).mp ht).2)
    refine ⟨a S,k.pushFin hS,?_⟩
    intro y hy j hij
    obtain ⟨x,hx,hxy⟩ := hbwd y hy
    obtain ⟨j,hj,rfl⟩ := (k.members _ _).mp (hxy.2.1.value hi hij)
    exact (k.mem _ _).mpr ((c.mem _ _).mp
      ((hA' _).mpr ⟨hbound x hx _ ((hxy.2.2 i hi0 j hj).mpr hij),(c.mem _ _).mpr hj⟩))
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := tt.lift_branch c k tr hw hC hB hK hE hx
    exact ⟨y,hy,(hC _).mp (hsub x hx),(hB _).mp (hEB y hy),hxy⟩

def groundSlowConclusion (w X : N) (Old : N → Prop) : Prop :=
  ∃ K, isSubset K X ∧ baireCompact K X w ∧ (∀ y, belongs y K → groundUltraMono y) ∧
    (∀ y, belongs y K → ∃ a, Old a ∧ groundMonPlus w a ∧
      ∀ q, Old q → groundBairePlus w q → groundGap w y a q) ∧
    (∀ x, Old x → ∃ y, belongs y K ∧ groundEventuallyLE x y w)

theorem GroundTailTrace.slow_conclusion (tr : GroundTailTrace e a) (back : GroundTailTrace a e)
    (c : GroundTailCheck e w) (k : GroundTailCheck a w) (hw : omegaSet w)
    (hU : groundSequences (e U) (e w) (e w))
    (hC : baireSpace C (e w)) (hB : baireSpace B (a w))
    {Old : N → Prop} {Old' : D → Prop}
    (hfwd : ∀ x, Old x → ∃ y, Old' y ∧ groundCheckedReal e a w x y)
    (hbwd : ∀ y, Old' y → ∃ x, Old x ∧ groundCheckedReal e a w x y)
    (h : groundSlowConclusion (e w) C Old) : groundSlowConclusion (a w) B Old' := by
  obtain ⟨K,hKC,hK,hmono,hgap,hdom⟩ := h
  obtain ⟨E,hEB,hE,hKE,hEK⟩ := tr.checked_compact back c k hw hU hC hB hKC hK
  refine ⟨E,hEB,hE,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hEK y hy
    exact hxy.mono c k (hmono x hx)
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hEK y hy
    obtain ⟨f,hf,hf',hf''⟩ := hgap x hx
    obtain ⟨g,hg,hfg⟩ := hfwd f hf
    refine ⟨g,hg,hfg.monPlus c k hf',?_⟩
    intro q hq hq'
    obtain ⟨p,hp,hpq⟩ := hbwd q hq
    exact hxy.gap hfg hpq c k (hf'' p hp (hpq.symm.plus k c hq'))
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hbwd y hy
    obtain ⟨f,hf,hxf⟩ := hdom x hx
    obtain ⟨g,hg,hfg⟩ := hKE f hf
    exact ⟨g,hg,c.lift_le k hxy.2.1 hfg.2.1 hxy.2.2 hfg.2.2 hxf⟩

end Michael.Internal
