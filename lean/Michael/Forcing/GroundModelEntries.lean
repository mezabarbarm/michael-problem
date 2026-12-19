module

public import Michael.Forcing.GroundModelTruth
public import Michael.Forcing.GroundFormulaCheck

/-!
# Active entries and the values of checked names

Membership in a value is witnessed by an actual pair in the name with an
actual condition in the generic. This excludes new elements of old sets,
including when the ground model is externally ill-founded.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t p s x y : M} {G : Set M}

theorem groundName.child (hy : groundName P y) (h : graphAt y x s) : groundName P x := by
  obtain ⟨U,hy,hu⟩ := hy
  exact ⟨U,hu.child_mem hy h,hu⟩

theorem groundForceMem.of_entry (ho : preorderOn P R) (hy : groundName P y)
    (hs : belongs s P) (h : graphAt y x s) : groundForceMem P R s x y := by
  obtain ⟨U,hy,hu⟩ := hy
  have hx := hu.child_mem hy h
  obtain ⟨E,N,a⟩ := atomicTables_exists hu R
  apply (a.forceMem_iff hs hx hy).mpr
  apply (a.2 s hs x hx y hy).2.mpr
  intro q hq hqs
  exact ⟨q,hq,ho.1 q hq,s,hs,hqs,x,h,
    (a.forceEq_iff hq hx hx).mp (groundForceEq.refl ho hq ⟨U,hx,hu⟩)⟩

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : preorderOn P R)
include hg ho

theorem entry_of_mem (hp : p ∈ G) (hm : groundForceMem P R p x y) :
    ∃ s ∈ G, ∃ z, graphAt y z s ∧ ∃ r ∈ G, groundForceEq P R r x z := by
  obtain ⟨_,U,E,N,hx,hy,a,h⟩ := hm
  obtain ⟨S,hS⟩ := ground_separate P
    (exQ (graphAtF 0 4 5 ⊓ exQ (graphAtF 1 6 5 ⊓ atomLookupF 2 4 3 6))) ![R,y,E,x]
  simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_graphAt,
    realize_atomLookup] at hS
  have ht : ∀ r, belongs r S ↔ belongs r P ∧
      ∃ s, graphAt R r s ∧ ∃ z, graphAt y z s ∧ atomLookup E r x z := hS
  have hloc : ∀ q, belongs q P → graphAt R q p → ∃ r, graphAt R r q ∧ belongs r S := by
    intro q hq hqp
    obtain ⟨r,hr,hrq,s,_,hrs,z,hz,he⟩ :=
      (a.2 p (hg.domain hp) x hx y hy).2.mp h q hq hqp
    exact ⟨r,hrq,(ht r).mpr ⟨hr,s,hrs,z,hz,he⟩⟩
  obtain ⟨r,hr,hr'⟩ := hg.local_meet ho hp S hloc
  obtain ⟨hrp,s,hrs,z,hz,he⟩ := (ht r).mp hr'
  exact ⟨s,hg.upward hr hrs,z,hz,r,hr,
    (a.forceEq_iff hrp hx (a.1.child_mem hy hz)).mpr he⟩

/-- The valuation equation for the quotient by a ground generic. -/
theorem belongs_iff_entry (u : hg.Extension ho) (y : GroundName P) :
    belongs u (hg.interpret ho y) ↔
      ∃ s ∈ G, ∃ z, ∃ h : graphAt y.val z s,
        u = hg.interpret ho ⟨z,y.property.child h⟩ := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := hg.interpret_surjective ho u
    obtain ⟨p,hp,hm⟩ := (hg.interpret_mem ho x y).mp h
    obtain ⟨s,hs,z,hz,h⟩ := hg.entry_of_mem ho hp hm
    exact ⟨s,hs,z,hz,(hg.interpret_eq ho x ⟨z,y.property.child hz⟩).mpr h⟩
  · rintro ⟨s,hs,z,hz,rfl⟩
    exact (hg.interpret_mem ho _ _).mpr ⟨s,hs,groundForceMem.of_entry ho y.property
      (hg.domain hs) hz⟩

omit ho [M ⊨ ZFC.theory] in
theorem top_mem (h : forcingOrder P R t) : t ∈ G := by
  obtain ⟨p,hp⟩ := hg.nonempty
  exact hg.upward hp (h.2.2.2.2 p (hg.domain hp))

omit ho
variable (h : forcingOrder P R t)
include h

theorem checked_eq {a b : M} (hx : checkedName P t x a) (hy : checkedName P t y b) :
    hg.interpret h.preorder ⟨a,hx.is_name⟩ = hg.interpret h.preorder ⟨b,hy.is_name⟩ ↔ x = y := by
  rw [interpret_eq]
  exact ⟨fun ⟨_,hp,he⟩ => (checkedName.eq_iff h (hg.domain hp) hx hy).mp he,
    fun e => ⟨t,hg.top_mem h,(checkedName.eq_iff h h.2.2.2.1 hx hy).mpr e⟩⟩

theorem checked_mem {a b : M} (hx : checkedName P t x a) (hy : checkedName P t y b) :
    belongs (hg.interpret h.preorder ⟨a,hx.is_name⟩)
      (hg.interpret h.preorder ⟨b,hy.is_name⟩) ↔ belongs x y := by
  rw [interpret_mem]
  exact ⟨fun ⟨_,hp,hm⟩ => (checkedName.mem_iff h (hg.domain hp) hx hy).mp hm,
    fun hm => ⟨t,hg.top_mem h,(checkedName.mem_iff h h.2.2.2.1 hx hy).mpr hm⟩⟩

/-- Every member of the value of a checked name is itself the value of
a checked name for an actual ground member. -/
theorem belongs_checked {b : M} (hy : checkedName P t y b) (u : hg.Extension h.preorder) :
    belongs u (hg.interpret h.preorder ⟨b,hy.is_name⟩) ↔
      ∃ x, belongs x y ∧ ∃ a, ∃ hx : checkedName P t x a,
        u = hg.interpret h.preorder ⟨a,hx.is_name⟩ := by
  constructor
  · intro hm
    obtain ⟨s,_,a,ha,he⟩ := (hg.belongs_iff_entry h.preorder u _).mp hm
    obtain ⟨x,hx,hax,_⟩ := hy.of_graph ha
    exact ⟨x,hx,a,hax,he⟩
  · rintro ⟨x,hxy,a,hx,rfl⟩
    exact (hg.checked_mem h hx hy).mpr hxy

end GroundGeneric
end Michael.Internal
