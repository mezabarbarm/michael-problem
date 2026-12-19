module

public import Michael.Model.GroundMichaelAssemblyFirst

/-! # Arithmetic of reals through compositions of generic extensions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M N D : Type u} [language.Structure M] [language.Structure N] [language.Structure D]
variable {e : M → N} {a : M → D} {w : M} {x y z : N} {p q r : D}

def groundCheckedReal (e : M → N) (a : M → D) (w : M) (x : N) (p : D) : Prop :=
  functionGraph x (e w) (e w) ∧ functionGraph p (a w) (a w) ∧
  ∀ i, belongs i w → ∀ j, belongs j w →
    (graphAt x (e i) (e j) ↔ graphAt p (a i) (a j))

namespace groundCheckedReal

theorem symm (h : groundCheckedReal e a w x p) : groundCheckedReal a e w p x :=
  ⟨h.2.1,h.1,fun i hi j hj => (h.2.2 i hi j hj).symm⟩

theorem trans {F : Type u} [language.Structure F] {d : M → F} {v : F}
    (h : groundCheckedReal e a w x p) (g : groundCheckedReal a d w p v) :
    groundCheckedReal e d w x v :=
  ⟨h.1,g.2.1,fun i hi j hj => (h.2.2 i hi j hj).trans (g.2.2 i hi j hj)⟩

variable [M ⊨ ZFC.theory] [N ⊨ ZFC.theory] [D ⊨ ZFC.theory]

omit [M ⊨ ZFC.theory] [N ⊨ ZFC.theory] in
theorem read (h : groundCheckedReal e a w x p) (k : GroundTailCheck a w)
    {i j : D} (hij : graphAt p i j) :
    ∃ s t, belongs s w ∧ belongs t w ∧ i = a s ∧ j = a t ∧ graphAt x (e s) (e t) := by
  have hi := (show functionOn p (a w) from ⟨_,h.2.1⟩).domain hij
  obtain ⟨s,hs,rfl⟩ := (k.members _ _).mp hi
  obtain ⟨t,ht,rfl⟩ := (k.members _ _).mp (h.2.1.value hi hij)
  exact ⟨s,t,hs,ht,rfl,rfl,(h.2.2 _ hs _ ht).mpr hij⟩

omit [N ⊨ ZFC.theory] in
theorem mono (h : groundCheckedReal e a w x p) (c : GroundTailCheck e w)
    (k : GroundTailCheck a w) (hx : groundUltraMono x) : groundUltraMono p := by
  intro i j b d hij hb hd
  obtain ⟨i,b,_,_,rfl,rfl,hib⟩ := h.read k hb
  obtain ⟨j,d,_,_,rfl,rfl,hjd⟩ := h.read k hd
  exact (k.subset _ _).mpr ((c.subset _ _).mp (hx _ _ _ _
    ((c.mem _ _).mpr ((k.mem _ _).mp hij)) hib hjd))

omit [N ⊨ ZFC.theory] in
theorem plus (h : groundCheckedReal e a w x p) (c : GroundTailCheck e w)
    (k : GroundTailCheck a w) (hx : groundBairePlus (e w) x) :
    groundBairePlus (a w) p := by
  refine ⟨h.2.1,?_⟩
  intro i j hij
  obtain ⟨i,j,_,_,rfl,rfl,hij'⟩ := h.read k hij
  exact (k.subset _ _).mpr ((c.subset _ _).mp (hx.2 _ _ hij'))

omit [N ⊨ ZFC.theory] in
theorem monPlus (h : groundCheckedReal e a w x p) (c : GroundTailCheck e w)
    (k : GroundTailCheck a w) (hx : groundMonPlus (e w) x) :
    groundMonPlus (a w) p :=
  ⟨h.2.1,h.mono c k hx.2.1,(h.plus c k ⟨hx.1,hx.2.2⟩).2⟩

theorem gap (h : groundCheckedReal e a w x p) (h' : groundCheckedReal e a w y q)
    (h'' : groundCheckedReal e a w z r)
    (c : GroundTailCheck e w) (k : GroundTailCheck a w)
    (hx : groundGap (e w) x y z) : groundGap (a w) p q r := by
  intro n hn
  obtain ⟨n,hn0,rfl⟩ := (k.members _ _).mp hn
  obtain ⟨i,j,hni,hij,hj,hg⟩ := hx _ ((c.mem _ _).mpr hn0)
  obtain ⟨i,j,_,_,rfl,rfl,hij'⟩ := h''.symm.read c hij
  refine ⟨_,_,(k.subset _ _).mpr ((c.subset _ _).mp hni),hij',
    (k.mem _ _).mpr ((c.mem _ _).mp hj),?_⟩
  intro l u v hil hlj hlu hlv
  obtain ⟨l,u,_,_,rfl,rfl,hlu'⟩ := h.read k hlu
  obtain ⟨l',v,_,_,he,rfl,hlv'⟩ := h'.read k hlv
  have he' := k.inj he
  subst l'
  exact (k.subset _ _).mpr ((c.subset _ _).mp (hg _ _ _
    ((c.subset _ _).mpr ((k.subset _ _).mp hil))
    ((c.subset _ _).mpr ((k.subset _ _).mp hlj)) hlu' hlv'))

end groundCheckedReal
end Michael.Internal
