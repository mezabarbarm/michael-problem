module

public import Michael.Forcing.GroundFormulaTables
public import Michael.Forcing.GroundUnique

/-!
# Faithfulness of checked names in a ground model

Uniqueness of a checked name and reflection of equality both use
internal Separation and Foundation on a transitive domain of checking.
We do not recurse externally on the membership relation.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t p x y a b z : M}

/-- Each member of x supplies an entry with weight t in its checked name. -/
theorem checkedName.child (hx : checkedName P t x a) (hz : belongs z x) :
    ∃ c, checkedName P t z c ∧ graphAt a c t := by
  obtain ⟨A,U,f,hx,ha,hf,hd⟩ := hx
  have hzA := hd.2.1 x hx z hz
  obtain ⟨c,hc,hzc,_⟩ := hd.2.2.1.1.2 z hzA
  obtain ⟨r,hr⟩ := pairCode_exists c t
  exact ⟨c,⟨A,U,f,hzA,hc,hzc,hd⟩,r,
    (hd.2.2.2 x hx a ha hf r).mpr ⟨z,hz,c,hzc,hr⟩,hr⟩

private theorem checked_subset (hx : checkedName P t x a) (hy : checkedName P t x b)
    (ih : ∀ z, belongs z x → ∀ c d, checkedName P t z c → checkedName P t z d → c = d) :
    isSubset a b := by
  intro r hr
  obtain ⟨z,hz,c,hc,hcr⟩ := hx.entry hr
  obtain ⟨d,hd,s,hs,hds⟩ := hy.child hz
  obtain rfl := ih z hz c d hc hd
  exact (hcr.unique hds).symm ▸ hs

theorem checkedName.unique (hx : checkedName P t x a) (hy : checkedName P t x b) :
    a = b := by
  by_contra hne
  obtain ⟨A,_,_,hxA,_,_,hd⟩ := id hx
  obtain ⟨D,hD⟩ := ground_separate A (exQ (exQ (
    checkedNameF 0 1 2 3 ⊓ (checkedNameF 0 1 2 4 ⊓ notQ (sameF 3 4))))) ![P,t]
  simp only [exQ, notQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_checkedName, realize_same] at hD
  have hD' : ∀ w, belongs w D ↔ belongs w A ∧
      ∃ c d, checkedName P t w c ∧ checkedName P t w d ∧ c ≠ d := hD
  obtain ⟨w,hw,hmin⟩ := ground_minimal
    (show ∃ w, belongs w D from ⟨x,(hD' x).mpr ⟨hxA,a,b,hx,hy,hne⟩⟩)
  obtain ⟨hwA,c,d,hc,hd',hne'⟩ := (hD' w).mp hw
  have ih : ∀ z, belongs z w → ∀ u v, checkedName P t z u → checkedName P t z v → u = v := by
    intro z hz u v hu hv
    by_contra hne''
    exact hmin z hz ((hD' z).mpr ⟨hd.2.1 w hwA z hz,u,v,hu,hv,hne''⟩)
  exact hne' (extensionality fun r =>
    ⟨checked_subset hc hd' ih r,checked_subset hd' hc ih r⟩)

/-- An entry of the checked name can be read as a checked child. -/
theorem checkedName.of_graph {c s : M} (hy : checkedName P t y b) (hg : graphAt b c s) :
    ∃ w, belongs w y ∧ checkedName P t w c ∧ s = t := by
  obtain ⟨r,hr,hpair⟩ := hg
  obtain ⟨w,hw,d,hd,hpair'⟩ := hy.entry hr
  obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
  exact ⟨w,hw,hd,rfl⟩

private theorem checked_mem_witness (ho : forcingOrder P R t)
    (hy : checkedName P t y b) (hm : groundForceMem P R p a b) :
    ∃ w d q, belongs w y ∧ checkedName P t w d ∧ groundForceEq P R q a d := by
  obtain ⟨hp,U,E,N,ha,hb,hT,h⟩ := hm
  obtain ⟨q,hq,_,s,_,_,d,hg,he⟩ :=
    (hT.2 p hp a ha b hb).2.mp h p hp (ho.1 p hp)
  obtain ⟨w,hw,hd,_⟩ := hy.of_graph hg
  exact ⟨w,d,q,hw,hd,⟨hq,U,E,N,ha,hT.1.child_mem hb hg,hT,he⟩⟩

private theorem checked_eq_witness (ho : forcingOrder P R t)
    (hx : checkedName P t x a) (hy : checkedName P t y b)
    (he : groundForceEq P R p a b) (hz : belongs z x) :
    ∃ w c d q, belongs w y ∧ checkedName P t z c ∧ checkedName P t w d ∧
      groundForceEq P R q c d := by
  obtain ⟨c,hc,hg⟩ := hx.child hz
  obtain ⟨hp,U,E,N,ha,hb,hT,h⟩ := he
  have hm := ((hT.2 p hp a ha b hb).1.mp h).1 c t ho.2.2.2.1 hg
    p hp (ho.1 p hp) (ho.2.2.2.2 p hp)
  obtain ⟨w,d,q,hw,hd,he⟩ := checked_mem_witness ho hy
    (show groundForceMem P R p c b from ⟨hp,U,E,N,hT.1.child_mem ha hg,hb,hT,hm⟩)
  exact ⟨w,c,d,q,hw,hc,hd,he⟩

theorem checkedName.reflect_eq (ho : forcingOrder P R t)
    (hx : checkedName P t x a) (hy : checkedName P t y b) (he : groundForceEq P R p a b) :
    x = y := by
  by_contra hne
  obtain ⟨A,_,_,hxA,_,_,hd⟩ := id hx
  obtain ⟨D,hD⟩ := ground_separate A (exQ (exQ (exQ (exQ (
    checkedNameF 0 2 3 5 ⊓ (checkedNameF 0 2 4 6 ⊓
      (groundForceEqF 0 1 7 5 6 ⊓ notQ (sameF 3 4)))))))) ![P,R,t]
  simp only [exQ, notQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_checkedName, realize_groundForceEq, realize_same] at hD
  have hD' : ∀ u, belongs u D ↔ belongs u A ∧
      ∃ v c d q, checkedName P t u c ∧ checkedName P t v d ∧
        groundForceEq P R q c d ∧ u ≠ v := hD
  obtain ⟨u,hu,hmin⟩ := ground_minimal
    (show ∃ u, belongs u D from ⟨x,(hD' x).mpr ⟨hxA,y,a,b,p,hx,hy,he,hne⟩⟩)
  obtain ⟨huA,v,c,d,q,hc,hd',he',hne'⟩ := (hD' u).mp hu
  have ih : ∀ z, belongs z u → ∀ w e f r, checkedName P t z e → checkedName P t w f →
      groundForceEq P R r e f → z = w := by
    intro z hz w e f r he hf h
    by_contra hne''
    exact hmin z hz ((hD' z).mpr ⟨hd.2.1 u huA z hz,w,e,f,r,he,hf,h,hne''⟩)
  apply hne'
  apply extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨w,e,f,r,hw,he,hf,h⟩ := checked_eq_witness ho hc hd' he' hz
    exact (ih z hz w e f r he hf h).symm ▸ hw
  · intro hz
    obtain ⟨w,e,f,r,hw,he,hf,h⟩ := checked_eq_witness ho hd' hc he'.symm hz
    exact (ih w hw z f e r hf he h.symm) ▸ hw

theorem checkedName.eq_iff (ho : forcingOrder P R t) (hp : belongs p P)
    (hx : checkedName P t x a) (hy : checkedName P t y b) :
    groundForceEq P R p a b ↔ x = y := by
  refine ⟨hx.reflect_eq ho hy, ?_⟩
  rintro rfl
  obtain rfl := hx.unique hy
  exact groundForceEq.refl ho.preorder hp hx.is_name

theorem checkedName.mem_iff (ho : forcingOrder P R t) (hp : belongs p P)
    (hx : checkedName P t x a) (hy : checkedName P t y b) :
    groundForceMem P R p a b ↔ belongs x y := by
  constructor
  · intro hm
    obtain ⟨w,d,q,hw,hd,he⟩ := checked_mem_witness ho hy hm
    exact (hx.reflect_eq ho hd he).symm ▸ hw
  · intro hxy
    obtain ⟨c,hc,hg⟩ := hy.child hxy
    obtain rfl := hx.unique hc
    obtain ⟨U,hb,hu⟩ := hy.is_name
    have ha := hu.child_mem hb hg
    obtain ⟨E,N,hT⟩ := atomicTables_exists hu R
    refine ⟨hp,U,E,N,ha,hb,hT,(hT.2 p hp a ha b hb).2.mpr ?_⟩
    intro q hq _
    exact ⟨q,hq,ho.1 q hq,t,ho.2.2.2.1,ho.2.2.2.2 q hq,a,hg,
      (hT.forceEq_iff hq ha ha).mp (groundForceEq.refl ho.preorder hq hx.is_name)⟩

end Michael.Internal
