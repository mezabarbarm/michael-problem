module

public import Michael.Ultra.GroundBar
public import Michael.Forcing.GroundCluster

/-!
# Accumulation of color vectors

A cluster point of vectors in a box stays in the box. The prefix
length and the lower bound for the index can be chosen independently.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w h v V : M}

def groundColorVector (w h v : M) : Prop :=
  functionGraph v w w ∧ ∀ i a b, graphAt v i a → graphAt h i b → belongs a b

def groundColorVectorF (w h v : Fin n) : Code n :=
  functionGraphF v w w ⊓ allQ (allQ (allQ
    (impQ (graphAtF v.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
        (Fin.last (n+1)).castSucc)
      (impQ (graphAtF h.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
        (Fin.last (n+2))) (belongsF (Fin.last (n+1)).castSucc (Fin.last (n+2)))))))

theorem realize_groundColorVector (w h v : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundColorVectorF w h v).Realize e z ↔ groundColorVector (z w) (z h) (z v) := by
  simp only [groundColorVectorF,groundColorVector,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    realize_functionGraph,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_color_limit (hw : omegaSet w) (hh : functionGraph h w w)
    (hv : functionOn V w) (hvec : ∀ i v, graphAt V i v → groundColorVector w h v) :
    ∃ v, groundColorVector w h v ∧ ∀ m k, belongs m w → belongs k w →
      ∃ i x, belongs k i ∧ graphAt V i x ∧ samePrefix v x m := by
  obtain ⟨v,hv',hcl⟩ := ground_cluster hw hv (fun i v h => (hvec i v h).1) (by
    intro i hi
    obtain ⟨b,hb,hib,_⟩ := hh.2 i hi
    exact ⟨b,groundFinite.omega_member hb,fun k a ⟨x,hx,ha⟩ => (hvec k x hx).2 i a b ha hib⟩)
  refine ⟨v,⟨hv',?_⟩,?_⟩
  · intro i a b ha hb
    have hi := (show functionOn v w from ⟨w,hv'⟩).domain ha
    obtain ⟨m,hm,hs⟩ := hw.1.2 i hi
    obtain ⟨j,x,hx,_,he⟩ := hcl m hm
    exact (hvec j x hx).2 i a b ((he i ((hs _).mpr (.inr rfl)) a).mp ha) hb
  · intro m k hm hk
    obtain ⟨l,hl,hml,hkl⟩ := hw.bound_step hm hk
    obtain ⟨i,x,hx,hli,he⟩ := hcl l hl
    exact ⟨i,x,(hw.member_ordinal (hv.domain hx)).1 l hli k hkl,hx,
      fun j hj => he j (hml j hj)⟩

end Michael.Internal
