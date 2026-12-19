module

public import Michael.Forcing.GroundFormulaRelations

/-!
# Composition of atomic relations on a ground set of names

If E and N satisfy the atomic equations, E ∘ E and N ∘ E (in path
order) satisfy the forward implications. The intermediate name after
a descent is a child of the intermediate name before the descent.
This calculation takes place on one internal set U and uses only
relations represented in the ground model.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R U V E N F L p q x y z : M}

theorem namePool.union (hu : namePool U P) (hv : namePool V P) :
    ∃ W, namePool W P ∧ ∀ x, belongs x W ↔ belongs x U ∨ belongs x V := by
  obtain ⟨W,hw⟩ := ground_union₂ U V
  refine ⟨W,?_,hw⟩
  intro x hx a ha
  rcases (hw x).mp hx with hx | hx
  · obtain ⟨u,hu',h⟩ := hu x hx a ha
    exact ⟨u,(hw u).mpr (.inl hu'),h⟩
  · obtain ⟨v,hv',h⟩ := hv x hx a ha
    exact ⟨v,(hw v).mpr (.inr hv'),h⟩

/-- Internal relational composition, with the same condition on both legs. -/
def tableComposite (P U A B C : M) : Prop :=
  ∀ p, belongs p P → ∀ x, belongs x U → ∀ y, belongs y U →
    (atomLookup C p x y ↔ ∃ z, belongs z U ∧ atomLookup A p x z ∧ atomLookup B p z y)

theorem tableComposite.exists_table (P U A B : M) : ∃ C, tableComposite P U A B C := by
  obtain ⟨C,hC⟩ := ground_table P U
    (exQ (belongsF 6 0 ⊓ (atomLookupF 1 3 4 6 ⊓ atomLookupF 2 3 6 5))) ![U,A,B]
  refine ⟨C,fun p hp x hx y hy => ?_⟩
  have h := hC p hp x hx y hy
  simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_atomLookup] at h
  exact h

omit [M ⊨ ZFC.theory] in
theorem atomicTables.eq_mono (a : atomicTables P R U E N) (ho : preorderOn P R)
    (hx : belongs x U) (hy : belongs y U) (he : atomLookup E p x y)
    (hq : graphAt R q p) : atomLookup E q x y := by
  obtain ⟨hq',hp⟩ := ho.2.1 q p hq
  exact (a.2 q hq' x hx y hy).1.mpr (((a.2 p hp x hx y hy).1.mp he).strengthen ho hq)

omit [M ⊨ ZFC.theory] in
theorem atomicTables.eq_symm (a : atomicTables P R U E N) (hp : belongs p P)
    (hx : belongs x U) (hy : belongs y U) (he : atomLookup E p x y) : atomLookup E p y x := by
  obtain ⟨h₁,h₂⟩ := (a.2 p hp x hx y hy).1.mp he
  exact (a.2 p hp y hy x hx).1.mpr ⟨h₂,h₁⟩

private theorem composed_subset (a : atomicTables P R U E N) (ho : preorderOn P R)
    (hL : tableComposite P U N E L)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U) (hz : belongs z U)
    (h₁ : atomLookup E p x z) (h₂ : atomLookup E p z y) : subEquation P R L p x y := by
  intro w s hs hw q hq hqp hqs
  have hw' := a.1.child_mem hx hw
  exact (hL q hq w hw' y hy).mpr ⟨z,hz,
    ((a.2 p hp x hx z hz).1.mp h₁).1 w s hs hw q hq hqp hqs,
    a.eq_mono ho hz hy h₂ hqp⟩

theorem atomicTables.composed_eq (a : atomicTables P R U E N) (ho : preorderOn P R)
    (hF : tableComposite P U E E F) (hL : tableComposite P U N E L)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U)
    (hf : atomLookup F p x y) : eqEquation P R L p x y := by
  obtain ⟨z,hz,h₁,h₂⟩ := (hF p hp x hx y hy).mp hf
  exact ⟨composed_subset a ho hL hp hx hy hz h₁ h₂,
    composed_subset a ho hL hp hy hx hz (a.eq_symm hp hz hy h₂) (a.eq_symm hp hx hz h₁)⟩

theorem atomicTables.composed_mem (a : atomicTables P R U E N) (ho : preorderOn P R)
    (hF : tableComposite P U E E F) (hL : tableComposite P U N E L)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U)
    (hl : atomLookup L p x y) : memEquation P R F p x y := by
  obtain ⟨z,hz,h₁,h₂⟩ := (hL p hp x hx y hy).mp hl
  intro q hq hqp
  obtain ⟨r,hr,hrq,s,hs,hrs,u,hu,hxu⟩ :=
    (a.2 p hp x hx z hz).2.mp h₁ q hq hqp
  have hu' := a.1.child_mem hz hu
  have hruy := ((a.2 p hp z hz y hy).1.mp h₂).1 u s hs hu r hr
    (ho.2.2 r q p hrq hqp) hrs
  obtain ⟨v,hv,hvr,t,ht,hvt,w,hw,huw⟩ :=
    (a.2 r hr u hu' y hy).2.mp hruy r hr (ho.1 r hr)
  exact ⟨v,hv,ho.2.2 v r q hvr hrq,t,ht,hvt,w,hw,
    (hF v hv x hx w (a.1.child_mem hy hw)).mpr
      ⟨u,hu',a.eq_mono ho hx hu' hxu hvr,huw⟩⟩

end Michael.Internal
