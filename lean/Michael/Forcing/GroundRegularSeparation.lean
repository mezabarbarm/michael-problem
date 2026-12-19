module

public import Michael.Forcing.GroundHistorySuccessor
public import Michael.Iteration.Iterand

/-! # Local separativity of the comparison table of a named order -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R b Q Z m K Y e t p x y : M}

theorem groundRegularStage.separates (h : groundRegularStage P R Q Z m K Y e t)
    (ho : forcingOrder P R b)
    (hs : ∀ (G : Set M) (hg : GroundGeneric P R G),
      separativeOn (hg.interpret ho.preorder ⟨Q,h.1.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.1.2.1⟩))
    (hp : belongs p P) (hx : belongs x Y) (hy : belongs y Y) (hn : ¬atomLookup t p x y) :
    ∃ q z, graphAt R q p ∧ belongs z Y ∧ atomLookup t q z x ∧
      ∀ r, graphAt R r q → ∀ u, belongs u Y → atomLookup t r u z → ¬atomLookup t r u y := by
  obtain ⟨hz,J,B,U,b',d,hJ,_,hB,hU,_,_,hd,ht⟩ := h
  obtain ⟨a,ha⟩ := hd.decodes hU hx
  obtain ⟨c,hc⟩ := hd.decodes hU hy
  let A : GroundName P := ⟨a,ha.name⟩
  let C : GroundName P := ⟨c,hc.name⟩
  let Z' : GroundName P := ⟨Z,hz.2.1⟩
  let Q' : GroundName P := ⟨Q,hz.1⟩
  let v : Fin 3 → GroundName P := ![Z',A,C]
  have he : Subtype.val ∘ v = ![Z,a,c] := by funext i; fin_cases i <;> rfl
  have hneg : ¬groundForces P R (graphAtF (0 : Fin 3) 1 2) p (Subtype.val ∘ v) := by
    rw [he]
    exact fun h => hn ((ht.compare_iff ho.preorder hz.2.1 hJ hU hd hp hx hy ha hc).mpr h)
  rw [groundForces_iff_generics ho.preorder hp] at hneg
  simp only [not_forall,realize_graphAt] at hneg
  obtain ⟨G,hg,hpg,hfail⟩ := hneg
  have haQ := (hg.interpret_mem ho.preorder A Q').mpr ⟨p,hpg,ha.mem hp⟩
  have hcQ := (hg.interpret_mem ho.preorder C Q').mpr ⟨p,hpg,hc.mem hp⟩
  obtain ⟨u,hu,hle,hin⟩ := hs G hg _ _ haQ hcQ hfail
  obtain ⟨z,hzY,w,hw,hwu⟩ := hg.letter ho.preorder hz hJ hB hU hd u hu
  have hzx : graphAt (hg.interpret ho.preorder Z') (hg.interpret ho.preorder w)
      (hg.interpret ho.preorder A) := hwu.symm ▸ hle
  obtain ⟨q,hq,hqle⟩ := (hg.interpreted_graph ho.preorder Z' w A).mp hzx
  let g : Fin 3 → GroundName P := ![Z',w,C]
  have hno : ¬groundCompatible (hg.interpret ho.preorder Z')
      (hg.interpret ho.preorder w) (hg.interpret ho.preorder C) := by
    rintro ⟨l,hl,hc⟩
    rw [hwu] at hl
    exact hin l (((hz.interpreted ho hg).2.1 _ _ hl).1) hl hc
  obtain ⟨r,hr,hrn⟩ := (hg.truth ho.preorder (notQ (groundCompatibleF (0 : Fin 3) 1 2)) g).mp (by
    simp only [notQ,BoundedFormula.realize_not,realize_groundCompatible]
    exact hno)
  obtain ⟨j,hj,hjp,hjq⟩ := hg.directed hpg hq
  obtain ⟨k,hk,hkj,hkr⟩ := hg.directed hj hr
  refine ⟨k,z,ho.2.2.1 _ _ _ hkj hjp,hzY,
    (ht.compare_iff ho.preorder hz.2.1 hJ hU hd (hg.domain hk) hzY hx hw ha).mpr
      (hqle.strengthen ho.preorder (ho.2.2.1 _ _ _ hkj hjq)),?_⟩
  intro l hl v hv hvz hvy
  have hlP := (ho.2.1 _ _ hl).1
  obtain ⟨H,hlH,hg'⟩ := exists_groundGeneric ho.preorder hlP
  have hrH := hg'.upward (hg'.upward hlH hl) hkr
  have hnot := (hg'.truth ho.preorder (notQ (groundCompatibleF (0 : Fin 3) 1 2)) g).mpr
    ⟨r,hrH,hrn⟩
  simp only [notQ,BoundedFormula.realize_not,realize_groundCompatible] at hnot
  obtain ⟨u,hu⟩ := hd.decodes hU hv
  let u' : GroundName P := ⟨u,hu.name⟩
  exact hnot ⟨hg'.interpret ho.preorder u',
    (hg'.interpreted_graph ho.preorder Z' u' w).mpr ⟨l,hlH,
      (ht.compare_iff ho.preorder hz.2.1 hJ hU hd hlP hv hzY hu hw).mp hvz⟩,
    (hg'.interpreted_graph ho.preorder Z' u' C).mpr ⟨l,hlH,
      (ht.compare_iff ho.preorder hz.2.1 hJ hU hd hlP hv hy hu hc).mp hvy⟩⟩

end Michael.Internal
