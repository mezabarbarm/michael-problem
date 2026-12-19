module

public import Michael.Forcing.GroundFormula
public import Michael.Forcing.GroundUnique

/-!
# The density lemma for forcing in an arbitrary ground model

A dense family of witnesses for an atomic formula may use different
internal tables. Agreement on overlaps lets us work in one fixed pair
of tables. The induction for compound formulas is external and finite.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M]
    {P R U E N p x y : M} {n : ℕ}

private theorem lookup_mem_dense (a : atomicTables P R U E N) (ho : preorderOn P R)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U)
    (h : ∀ q, belongs q P → graphAt R q p →
      ∃ r, belongs r P ∧ graphAt R r q ∧ atomLookup N r x y) :
    atomLookup N p x y := by
  apply (a.2 p hp x hx y hy).2.mpr
  intro q hq hqp
  obtain ⟨r,hr,hrq,hm⟩ := h q hq hqp
  obtain ⟨v,hv,hvr,hw⟩ := (a.2 r hr x hx y hy).2.mp hm r hr (ho.1 r hr)
  exact ⟨v,hv,ho.2.2 v r q hvr hrq,hw⟩

variable [M ⊨ ZFC.theory]

private theorem sub_equation_dense (a : atomicTables P R U E N) (ho : preorderOn P R)
    (hx : belongs x U) (hy : belongs y U)
    (h : ∀ q, belongs q P → graphAt R q p →
      ∃ r, belongs r P ∧ graphAt R r q ∧ subEquation P R N r x y) :
    subEquation P R N p x y := by
  intro z s hs hzs q hq hqp hqs
  apply lookup_mem_dense a ho hq (a.1.child_mem hx hzs) hy
  intro v hv hvq
  obtain ⟨r,hr,hrv,hsub⟩ := h v hv (ho.2.2 v q p hvq hqp)
  exact ⟨r,hr,hrv,hsub z s hs hzs r hr (ho.1 r hr)
    (ho.2.2 r v s hrv (ho.2.2 v q s hvq hqs))⟩

theorem groundForceEq.of_dense (ho : preorderOn P R) (hp : belongs p P)
    (h : ∀ q, belongs q P → graphAt R q p →
      ∃ r, belongs r P ∧ graphAt R r q ∧ groundForceEq P R r x y) :
    groundForceEq P R p x y := by
  obtain ⟨_,_,_,_,U,E,N,hx,hy,a,_⟩ := h p hp (ho.1 p hp)
  have hd : ∀ q, belongs q P → graphAt R q p →
      ∃ r, belongs r P ∧ graphAt R r q ∧ eqEquation P R N r x y := by
    intro q hq hqp
    obtain ⟨r,hr,hrq,he⟩ := h q hq hqp
    exact ⟨r,hr,hrq,(a.2 r hr x hx y hy).1.mp ((a.forceEq_iff hr hx hy).mp he)⟩
  apply (a.forceEq_iff hp hx hy).mpr
  apply (a.2 p hp x hx y hy).1.mpr
  constructor
  · apply sub_equation_dense a ho hx hy
    intro q hq hqp
    obtain ⟨r,hr,hrq,hsub,_⟩ := hd q hq hqp
    exact ⟨r,hr,hrq,hsub⟩
  · apply sub_equation_dense a ho hy hx
    intro q hq hqp
    obtain ⟨r,hr,hrq,_,hsub⟩ := hd q hq hqp
    exact ⟨r,hr,hrq,hsub⟩

theorem groundForceMem.of_dense (ho : preorderOn P R) (hp : belongs p P)
    (h : ∀ q, belongs q P → graphAt R q p →
      ∃ r, belongs r P ∧ graphAt R r q ∧ groundForceMem P R r x y) :
    groundForceMem P R p x y := by
  obtain ⟨_,_,_,_,U,E,N,hx,hy,a,_⟩ := h p hp (ho.1 p hp)
  apply (a.forceMem_iff hp hx hy).mpr
  apply lookup_mem_dense a ho hp hx hy
  intro q hq hqp
  obtain ⟨r,hr,hrq,hm⟩ := h q hq hqp
  exact ⟨r,hr,hrq,(a.forceMem_iff hr hx hy).mp hm⟩

/-- If conditions forcing a formula are dense below p, then p forces it. -/
theorem groundForces.of_dense {φ : Code n} {v : Fin n → M}
    (ho : preorderOn P R) (hp : belongs p P)
    (h : ∀ q, belongs q P → graphAt R q p →
      ∃ r, belongs r P ∧ graphAt R r q ∧ groundForces P R φ r v) :
    groundForces P R φ p v := by
  induction φ generalizing p with
  | falsum =>
    obtain ⟨_,_,_,hf⟩ := h p hp (ho.1 p hp)
    exact hf
  | equal x y => exact groundForceEq.of_dense ho hp h
  | rel r ts =>
    cases r
    exact groundForceMem.of_dense ho hp h
  | imp φ ψ _ ih =>
    rw [groundForces]
    refine ⟨hp,fun q hq hqp hφ => ?_⟩
    apply ih hq
    intro s hs hsq
    obtain ⟨r,hr,hrs,himp⟩ := h s hs (ho.2.2 s q p hsq hqp)
    rw [groundForces] at himp
    exact ⟨r,hr,hrs,himp.2 r hr (ho.1 r hr)
      (hφ.strengthen ho (ho.2.2 r s q hrs hsq))⟩
  | all φ ih =>
    rw [groundForces]
    refine ⟨hp,fun x hx => ?_⟩
    apply ih hp
    intro q hq hqp
    obtain ⟨r,hr,hrq,hall⟩ := h q hq hqp
    rw [groundForces] at hall
    exact ⟨r,hr,hrq,hall.2 x hx⟩

end Michael.Internal
