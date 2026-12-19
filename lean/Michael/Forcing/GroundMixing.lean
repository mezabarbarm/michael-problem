module

public import Michael.Forcing.GroundNameOperations
public import Michael.Forcing.GroundUniformize

/-!
# Mixing internal names

An internal relation assigns names to conditions. Compatible conditions
receive the same name. The mix contains a child below both its original
condition and the condition assigning its parent. The proof of forced
equality uses the atomic equations directly.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R U A F p q x y Q : M}

def groundCompatible (R p q : M) : Prop :=
  ∃ r, graphAt R r p ∧ graphAt R r q

def groundCompatibleF (R p q : Fin n) : Code n :=
  exQ (graphAtF R.castSucc (Fin.last n) p.castSucc ⊓
    graphAtF R.castSucc (Fin.last n) q.castSucc)

theorem realize_groundCompatible (R p q : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCompatibleF R p q).Realize a v ↔ groundCompatible (v R) (v p) (v q) := by
  simp only [groundCompatibleF,groundCompatible,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

theorem groundCompatible.symm (h : groundCompatible R p q) : groundCompatible R q p := by
  obtain ⟨r,hp,hq⟩ := h
  exact ⟨r,hq,hp⟩

variable [M ⊨ ZFC.theory]

/-- An internal family of names is contained in a single internal pool. -/
theorem ground_name_pool (hA : ∀ x, belongs x A → groundName P x) :
    ∃ U, namePool U P ∧ isSubset A U := by
  obtain ⟨G,hG,hG'⟩ := ground_uniformize A (belongsF 1 2 ⊓ namePoolF 2 0) ![P] (by
    intro x hx
    obtain ⟨U,hu⟩ := hA x hx
    refine ⟨U,?_⟩
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_namePool]
    exact hu)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_namePool] at hG'
  obtain ⟨B,hb⟩ := hG
  obtain ⟨D,hD⟩ := ground_separate B (namePoolF 1 0) ![P]
  simp only [realize_namePool] at hD
  obtain ⟨T,hT⟩ := ground_union D
  refine ⟨T,?_,?_⟩
  · intro x hx a ha
    obtain ⟨V,hv,hxv⟩ := (hT x).mp hx
    have hpool : namePool V P := ((hD V).mp hv).2
    obtain ⟨z,hz,rest⟩ := hpool x hxv a ha
    exact ⟨z,(hT _).mpr ⟨V,hv,hz⟩,rest⟩
  · intro x hx
    obtain ⟨V,hv,he,_⟩ := hb.2 x hx
    exact (hT x).mpr ⟨V,(hD _).mpr ⟨hv,(hG' _ _ he).2⟩,(hG' _ _ he).1⟩

/-- Mix a relation of compatible assignments. No antichain on the whole
of P and no external set of names is needed. -/
theorem ground_mixing (ho : preorderOn P R) (hU : namePool U P)
    (hd : ∀ p x, graphAt F p x → belongs p P ∧ belongs x U)
    (hcompat : ∀ p x q y, graphAt F p x → graphAt F q y → groundCompatible R p q → x = y) :
    ∃ y, groundName P y ∧ ∀ p x, graphAt F p x → groundForceEq P R p y x := by
  obtain ⟨y,hy,he⟩ := ground_relation_name hU
    (exQ (exQ (exQ (graphAtF 0 4 5 ⊓ (graphAtF 5 2 6 ⊓
      (graphAtF 1 3 4 ⊓ graphAtF 1 3 6)))))) ![F,R]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at he
  have entry (z s : M) : graphAt y z s ↔
      ∃ q x t, graphAt F q x ∧ graphAt x z t ∧ graphAt R s q ∧ graphAt R s t := by
    refine (he z s).trans ⟨And.right ∘ And.right,?_⟩
    rintro ⟨q,x,t,hqx,hxz,hsq,hst⟩
    exact ⟨hU.child_mem (hd q x hqx).2 hxz,(ho.2.1 _ _ hsq).1,q,x,t,hqx,hxz,hsq,hst⟩
  refine ⟨y,hy,fun p x hpx => ?_⟩
  obtain ⟨hp,hx⟩ := hd p x hpx
  have hn : groundName P x := ⟨U,hx,hU⟩
  obtain ⟨V,hyV,hV⟩ := id hy
  obtain ⟨W,hW,hw⟩ := hU.union hV
  have hxW := (hw x).mpr (.inl hx)
  have hyW := (hw y).mpr (.inr hyV)
  obtain ⟨E,N,a⟩ := atomicTables_exists hW R
  apply (a.forceEq_iff hp hyW hxW).mpr
  apply (a.2 p hp y hyW x hxW).1.mpr
  constructor
  · intro z s _ hys r hr hrp hrs
    obtain ⟨q,u,t,hqu,huz,hsq,hst⟩ := (entry z s).mp hys
    obtain rfl := hcompat p x q u hpx hqu ⟨r,hrp,ho.2.2 _ _ _ hrs hsq⟩
    have ht := (ho.2.1 _ _ hst).2
    exact (a.forceMem_iff hr (hW.child_mem hyW hys) hxW).mp
      ((groundForceMem.of_entry ho hn ht huz).strengthen ho (ho.2.2 _ _ _ hrs hst))
  · intro z s _ hxs r hr hrp hrs
    have hyr := (entry z r).mpr ⟨p,x,s,hpx,hxs,hrp,hrs⟩
    exact (a.forceMem_iff hr (hW.child_mem hxW hxs) hyW).mp
      (groundForceMem.of_entry ho hy hr hyr)

/-- Convenient interface for a definable family of compatible assignments. -/
theorem ground_definable_mix (ho : preorderOn P R) (hU : namePool U P)
    (φ : Code (n+2)) (v : Fin n → M) (r : M → M → Prop)
    (hr : ∀ p x, φ.Realize default (Fin.snoc (Fin.snoc v p) x) ↔ r p x)
    (hc : ∀ p x q y, r p x → r q y → groundCompatible R p q → x = y) :
    ∃ y, groundName P y ∧ ∀ p, belongs p P → ∀ x, belongs x U →
      r p x → groundForceEq P R p y x := by
  obtain ⟨F,hF⟩ := ground_graph P U φ v
  simp only [hr] at hF
  have hf (p x : M) : graphAt F p x ↔ belongs p P ∧ belongs x U ∧ r p x := by
    constructor
    · rintro ⟨a,ha,hax⟩
      obtain ⟨q,hq,y,hy,hqy,he⟩ := (hF a).mp ha
      obtain ⟨rfl,rfl⟩ := hax.inj he
      exact ⟨hq,hy,hqy⟩
    · rintro ⟨hp,hx,h⟩
      obtain ⟨a,ha⟩ := pairCode_exists p x
      exact ⟨a,(hF a).mpr ⟨p,hp,x,hx,h,ha⟩,ha⟩
  obtain ⟨y,hy,he⟩ := ground_mixing (F := F) ho hU
    (fun p x h => ⟨((hf p x).mp h).1,((hf p x).mp h).2.1⟩)
    (fun p x q y h k => hc p x q y ((hf p x).mp h).2.2 ((hf q y).mp k).2.2)
  exact ⟨y,hy,fun p hp x hx h => he p x ((hf _ _).mpr ⟨hp,hx,h⟩)⟩

/-- Agree with x below p, and with y at every condition incompatible with p. -/
theorem ground_mix_two (ho : preorderOn P R) (hp : belongs p P)
    (hx : groundName P x) (hy : groundName P y) :
    ∃ z, groundName P z ∧ groundForceEq P R p z x ∧
      ∀ q, belongs q P → (¬∃ r, graphAt R r q ∧ graphAt R r p) → groundForceEq P R q z y := by
  obtain ⟨U,hx,hU⟩ := hx
  obtain ⟨V,hy,hV⟩ := hy
  obtain ⟨W,hW,hw⟩ := hU.union hV
  let r := fun q u => (q = p ∧ u = x) ∨ (¬groundCompatible R q p ∧ u = y)
  let φ : Code 6 := (sameF 4 0 ⊓ sameF 5 1) ⊔ (notQ (groundCompatibleF 3 4 0) ⊓ sameF 5 2)
  have hr (q u : M) : φ.Realize default (Fin.snoc (Fin.snoc ![p,x,y,R] q) u) ↔ r q u := by
    simp only [φ,notQ,BoundedFormula.realize_not,BoundedFormula.realize_sup,
      BoundedFormula.realize_inf,realize_same,realize_groundCompatible]
    rfl
  obtain ⟨z,hz,he⟩ := ground_definable_mix ho hW φ ![p,x,y,R] r hr (by
    rintro q u s v (⟨rfl,rfl⟩|⟨hq,rfl⟩) (⟨e,rfl⟩|⟨hs,rfl⟩) h
    · rfl
    · exact (hs h.symm).elim
    · exact (hq (e ▸ h)).elim
    · rfl)
  exact ⟨z,hz,he p hp x ((hw x).mpr (.inl hx)) (.inl ⟨rfl,rfl⟩),
    fun q hq hn => he q hq y ((hw y).mpr (.inr hy)) (.inr ⟨hn,rfl⟩)⟩

/-- Extend a locally forced member of Q to a total member, using a
given total member as the default off the local condition. -/
theorem groundForceMem.normalize (hm : groundForceMem P R p x Q) (ho : preorderOn P R)
    (hy : groundName P y) (hyQ : ∀ q, belongs q P → groundForceMem P R q y Q) :
    ∃ z, groundName P z ∧ groundForceEq P R p z x ∧
      ∀ q, belongs q P → groundForceMem P R q z Q := by
  obtain ⟨hp,U,_,_,hx,_,a,_⟩ := id hm
  obtain ⟨z,hz,he,hout⟩ := ground_mix_two ho hp (show groundName P x from ⟨U,hx,a.1⟩) hy
  refine ⟨z,hz,he,fun q hq => groundForceMem.of_dense ho hq ?_⟩
  intro s hs _
  by_cases h : groundCompatible R s p
  · obtain ⟨r,hrs,hrp⟩ := h
    exact ⟨r,(ho.2.1 _ _ hrs).1,hrs,(hm.congr_left he.symm ho).strengthen ho hrp⟩
  · exact ⟨s,hs,ho.1 _ hs,(hyQ s hs).congr_left (hout s hs h).symm ho⟩

end Michael.Internal
