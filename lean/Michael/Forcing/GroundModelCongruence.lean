module

public import Michael.Forcing.GroundFormulaTables
public import Michael.Forcing.GroundModelComposition
public import Michael.Forcing.GroundUnique

/-!
# Congruence for equality of internal names

Composition gives a pair of post-fixed relations inside one pool.
Maximality then proves transitivity and substitution. Uniqueness allows
the initial witnesses to have been computed on different pools.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R U E N p x y z : M}

private theorem atomicTables.compose (a : atomicTables P R U E N) (ho : preorderOn P R)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U) (hz : belongs z U)
    (h₂ : groundForceEq P R p y z) :
    (groundForceEq P R p x y → groundForceEq P R p x z) ∧
    (groundForceMem P R p x y → groundForceMem P R p x z) := by
  obtain ⟨F,hF⟩ := tableComposite.exists_table P U E E
  obtain ⟨L,hL⟩ := tableComposite.exists_table P U N E
  have h : postfixedTables P R U F L :=
    fun _ hq _ hu _ hv =>
      ⟨a.composed_eq ho hF hL hq hu hv, a.composed_mem ho hF hL hq hu hv⟩
  obtain ⟨e,m⟩ := atomicTables.of_postfixed a.1 h hp hx hz
  have he := (a.forceEq_iff hp hy hz).mp h₂
  exact ⟨fun he' => e ((hF _ hp _ hx _ hz).mpr ⟨y,hy,(a.forceEq_iff hp hx hy).mp he',he⟩),
    fun hm => m ((hL _ hp _ hx _ hz).mpr ⟨y,hy,(a.forceMem_iff hp hx hy).mp hm,he⟩)⟩

theorem groundForceEq.trans (h₁ : groundForceEq P R p x y) (h₂ : groundForceEq P R p y z)
    (ho : preorderOn P R) : groundForceEq P R p x z := by
  obtain ⟨hp,U,_,_,hx,hy,a,_⟩ := id h₁
  obtain ⟨_,V,_,_,_,hz,b,_⟩ := id h₂
  obtain ⟨W,hw,hw'⟩ := a.1.union b.1
  obtain ⟨E,N,c⟩ := atomicTables_exists hw R
  exact (c.compose ho hp ((hw' x).mpr (.inl hx)) ((hw' y).mpr (.inl hy))
    ((hw' z).mpr (.inr hz)) h₂).1 h₁

theorem groundForceMem.congr_right (h₁ : groundForceMem P R p x y)
    (h₂ : groundForceEq P R p y z) (ho : preorderOn P R) : groundForceMem P R p x z := by
  obtain ⟨hp,U,_,_,hx,hy,a,_⟩ := id h₁
  obtain ⟨_,V,_,_,_,hz,b,_⟩ := id h₂
  obtain ⟨W,hw,hw'⟩ := a.1.union b.1
  obtain ⟨E,N,c⟩ := atomicTables_exists hw R
  exact (c.compose ho hp ((hw' x).mpr (.inl hx)) ((hw' y).mpr (.inl hy))
    ((hw' z).mpr (.inr hz)) h₂).2 h₁

theorem groundForceMem.congr_left (hm : groundForceMem P R p x y)
    (he : groundForceEq P R p x z) (ho : preorderOn P R) : groundForceMem P R p z y := by
  obtain ⟨hp,U,E,N,hx,hy,a,h⟩ := hm
  obtain ⟨_,V,_,_,_,hz,b,_⟩ := id he
  obtain ⟨W,hw,hw'⟩ := a.1.union b.1
  obtain ⟨F,L,c⟩ := atomicTables_exists hw R
  have hy' := (hw' y).mpr (.inl hy)
  have hz' := (hw' z).mpr (.inr hz)
  apply (c.forceMem_iff hp hz' hy').mpr
  apply (c.2 p hp z hz' y hy').2.mpr
  intro q hq hqp
  obtain ⟨r,hr,hrq,s,hs,hrs,u,hu,hxu⟩ := (a.2 p hp x hx y hy).2.mp h q hq hqp
  have hxr := (a.forceEq_iff hr hx (a.1.child_mem hy hu)).mpr hxu
  have hzr := he.symm.strengthen ho (ho.2.2 _ _ _ hrq hqp)
  exact ⟨r,hr,hrq,s,hs,hrs,u,hu,
    (c.forceEq_iff hr hz' (hw.child_mem hy' hu)).mp (hzr.trans hxr ho)⟩

end Michael.Internal
