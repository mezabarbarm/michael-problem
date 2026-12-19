module

public import Michael.Forcing.GroundMaximum
public import Michael.Forcing.GroundRegularStage

/-!
# Regular letters for local names

A member forced only below a single prefix is normalized by mixing with
the greatest element. The total name can be coded by a letter. The same
letter works at every stronger prefix.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {n : ℕ}
variable {P R Q Z m K Y i t J C U b d p u v : M}

theorem groundRegularMembers.local_code (hU : groundRegularMembers P R Q J C U)
    (ho : preorderOn P R) (hz : groundRegularOrder P R Q Z m)
    (hj : groundChildren J Q) (hc : groundRegularCarrier P R C)
    (hu : groundForceMem P R p u Q) :
    ∃ f, belongs f U ∧ ∃ a, groundRegularRealizes P R Q f a ∧ groundForceEq P R p a u := by
  obtain ⟨a,ha,he,haQ⟩ := hu.normalize ho hz.2.2.1 (fun _ => hz.greatest ho)
  obtain ⟨f,⟨hf,hfa⟩,_⟩ := hU.code ho hz.1 hj hc ha haQ
  exact ⟨f,hf,a,hfa,he⟩

theorem groundRegularReader.local_letter (hd : groundRegularReader U K i b Y d)
    (ho : preorderOn P R) (hz : groundRegularOrder P R Q Z m)
    (hj : groundChildren J Q) (hc : groundRegularCarrier P R C)
    (hU : groundRegularMembers P R Q J C U) (hu : groundForceMem P R p u Q) :
    ∃ x, belongs x Y ∧ ∃ a, groundRegularDecodes P R Q d x a ∧ groundForceEq P R p a u := by
  obtain ⟨f,hf,a,hfa,he⟩ := hU.local_code ho hz hj hc hu
  obtain ⟨x,hx,hxf⟩ := hd.1.2 f hf
  exact ⟨x,hx,a,⟨f,hxf,hfa⟩,he⟩

theorem groundRegularStage.local_compare (h : groundRegularStage P R Q Z m K Y i t)
    (ho : preorderOn P R) (hu : groundForceMem P R p u Q) (hv : groundForceMem P R p v Q) :
    ∃ x, belongs x Y ∧ ∃ y, belongs y Y ∧ ∀ q, graphAt R q p →
      (atomLookup t q x y ↔ groundForcedGraph P R q Z u v) := by
  obtain ⟨hz,_,_,_,_,_,hj,_,hc,hU,_,_,hd,ht⟩ := h
  obtain ⟨x,hx,a,ha,he⟩ := hd.local_letter ho hz hj hc hU hu
  obtain ⟨y,hy,c,hc',he'⟩ := hd.local_letter ho hz hj hc hU hv
  obtain ⟨_,A,_,_,hu,_,hA,_⟩ := hu
  obtain ⟨_,B,_,_,hv,_,hB,_⟩ := hv
  have un : groundName P u := ⟨A,hu,hA.1⟩
  have vn : groundName P v := ⟨B,hv,hB.1⟩
  refine ⟨x,hx,y,hy,fun q hq => ?_⟩
  have hp := (ho.2.1 _ _ hq).1
  refine (ht.compare_iff ho hz.2.1 hj hU hd hp hx hy ha hc').trans ?_
  have e := he.strengthen ho hq
  have e' := he'.strengthen ho hq
  exact ⟨fun h => h.congr ho hp hz.2.1 ha.name hc'.name un vn e e',
    fun h => h.congr ho hp hz.2.1 un vn ha.name hc'.name e.symm e'.symm⟩

/-- A forced existential restricted to the named carrier can be
witnessed by one decoded letter at the original condition. -/
theorem groundRegularReader.witness (hd : groundRegularReader U K i b Y d)
    (ho : preorderOn P R) (hz : groundRegularOrder P R Q Z m)
    (hj : groundChildren J Q) (hc : groundRegularCarrier P R C)
    (hU : groundRegularMembers P R Q J C U)
    {φ : Code (n+1)} {a : Fin n → M} (ha : ∀ j, groundName P (a j))
    (hf : groundForces P R φ.ex p a)
    (hm : ∀ x, groundName P x → groundForces P R φ p (Fin.snoc a x) → groundForceMem P R p x Q) :
    ∃ x, belongs x Y ∧ ∃ u, groundRegularDecodes P R Q d x u ∧
      groundForces P R φ p (Fin.snoc a u) := by
  obtain ⟨z,hz',hφ⟩ := hf.maximum ho ha
  obtain ⟨x,hx,u,hu,he⟩ := hd.local_letter ho hz hj hc hU (hm _ hz' hφ)
  exact ⟨x,hx,u,hu,hφ.last_congr ho he.1 ha hz' hu.name he.symm⟩

/-- The reader covers every member in each generic extension. -/
theorem GroundGeneric.letter {G : Set M} (hg : GroundGeneric P R G) (ho : preorderOn P R)
    (hz : groundRegularOrder P R Q Z m) (hj : groundChildren J Q)
    (hc : groundRegularCarrier P R C) (hU : groundRegularMembers P R Q J C U)
    (hd : groundRegularReader U K i b Y d)
    (a : hg.Extension ho) (ha : belongs a (hg.interpret ho ⟨Q,hz.1⟩)) :
    ∃ x, belongs x Y ∧ ∃ u : GroundName P, groundRegularDecodes P R Q d x u.val ∧
      hg.interpret ho u = a := by
  obtain ⟨z,rfl⟩ := hg.interpret_surjective ho a
  obtain ⟨p,hp,hm⟩ := (hg.interpret_mem ho z ⟨Q,hz.1⟩).mp ha
  obtain ⟨x,hx,u,hu,he⟩ := hd.local_letter ho hz hj hc hU hm
  exact ⟨x,hx,⟨u,hu.name⟩,hu,(hg.interpret_eq ho _ z).mpr ⟨p,hp,he⟩⟩

end Michael.Internal
