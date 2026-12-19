module

public import Michael.Forcing.GroundRealCapture

/-!
# Transport of subsets of old sets from a prefix to the full extension

The lifted name has checked elements and conditions selected by the original
membership values. This construction works in arbitrary grounds and does not
require external well-founded recursion on their names.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b F D X Y : M}

theorem GroundProjection.lift_name (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b) (A x : M) :
    ∃ z : GroundName P, ∀ u p, graphAt z.val u p ↔
      ∃ a, belongs a A ∧ checkedName P t a u ∧
        ∃ q, graphAt F p q ∧ groundForceMem Q S q (hs.check a).val x := by
  obtain ⟨U,hA,hu⟩ := (ho.checked A).is_name
  let φ : Code 10 := exQ (belongsF 10 7 ⊓ (checkedNameF 0 2 10 8 ⊓ exQ (graphAtF 6 9 11 ⊓
    exQ (checkedNameF 3 5 10 12 ⊓ groundForceMemF 3 4 11 12 1))))
  obtain ⟨z,hz,he⟩ := ground_relation_name hu φ ![P,x,t,Q,S,b,F,A]
  have eq (u p : M) : graphAt z u p ↔ belongs u U ∧ belongs p P ∧
      ∃ a, belongs a A ∧ checkedName P t a u ∧
        ∃ q, graphAt F p q ∧ ∃ c, checkedName Q b a c ∧ groundForceMem Q S q c x := by
    simp only [he,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_checkedName,realize_graphAt,realize_groundForceMem]
    rfl
  refine ⟨⟨z,hz⟩,fun u p => (eq u p).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,_,a,ha,hc,q,hpq,c,hc',hm⟩
    exact ⟨a,ha,hc,q,hpq,(hc'.unique (hs.checked a)) ▸ hm⟩
  · rintro ⟨a,ha,hc,q,hpq,hm⟩
    obtain ⟨v,hv,hv'⟩ := (ho.checked A).child ha
    exact ⟨(hv.unique hc) ▸ hu.child_mem hA hv',
      (show functionOn F P from ⟨Q,hf.graph⟩).domain hpq,
      a,ha,hc,q,hpq,_,hs.checked a,hm⟩

theorem GroundProjection.lift_trace (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b) (A : M) (x : GroundName Q) :
    ∃ z : GroundName P, ∀ {G : Set M} (hg : GroundGeneric P R G),
      let hq := hg.project ho.preorder hf
      isSubset (hg.interpret ho.preorder z) (hg.embed ho A) ∧
      ∀ a, belongs a A →
        (belongs (hg.embed ho a) (hg.interpret ho.preorder z) ↔
          belongs (hq.embed hs a) (hq.interpret hs.preorder x)) := by
  obtain ⟨z,hz⟩ := hf.lift_name ho hs A x.val
  refine ⟨z,fun {G} hg => ?_⟩
  let hq := hg.project ho.preorder hf
  constructor
  · intro u hu
    obtain ⟨p,_,v,hv,rfl⟩ := (hg.belongs_iff_entry ho.preorder u z).mp hu
    obtain ⟨a,ha,hc,_⟩ := (hz v p).mp hv
    exact (hg.belongs_embed_iff ho _ A).mpr
      ⟨a,ha,(hg.checked_eq ho hc (ho.checked a)).mpr rfl⟩
  · intro a ha
    constructor
    · intro hm
      obtain ⟨p,hp,u,hu,hau⟩ := (hg.belongs_iff_entry ho.preorder _ z).mp hm
      obtain ⟨a',_,hc,q,hpq,hm⟩ := (hz u p).mp hu
      obtain rfl := (hg.checked_eq ho (ho.checked a) hc).mp hau
      exact (hq.interpret_mem hs.preorder (hs.check a) x).mpr ⟨q,⟨p,hp,hpq⟩,hm⟩
    · intro hm
      obtain ⟨q,⟨p,hp,hpq⟩,hqmem⟩ :=
        (hq.interpret_mem hs.preorder (hs.check a) x).mp hm
      exact (hg.interpret_mem ho.preorder (ho.check a) z).mpr
        ⟨p,hp,groundForceMem.of_entry ho.preorder z.property (hg.domain hp)
          ((hz _ _).mpr ⟨a,ha,ho.checked a,q,hpq,hqmem⟩)⟩

theorem GroundProjection.lift_function (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b) (hd : groundProduct D X Y)
    (x : GroundName Q) :
    ∃ z : GroundName P, ∀ {G : Set M} (hg : GroundGeneric P R G),
      let hq := hg.project ho.preorder hf
      functionGraph (hq.interpret hs.preorder x) (hq.embed hs X) (hq.embed hs Y) →
        functionGraph (hg.interpret ho.preorder z) (hg.embed ho X) (hg.embed ho Y) ∧
        ∀ a, belongs a X → ∀ b, belongs b Y →
          (graphAt (hg.interpret ho.preorder z) (hg.embed ho a) (hg.embed ho b) ↔
            graphAt (hq.interpret hs.preorder x) (hq.embed hs a) (hq.embed hs b)) := by
  obtain ⟨z,hz⟩ := hf.lift_trace ho hs D x
  refine ⟨z,fun {G} hg => ?_⟩
  dsimp only
  intro hx
  let hq := hg.project ho.preorder hf
  obtain ⟨hg',he⟩ := hq.function_of_trace hs hg ho hd (hz hg).1
    (fun a ha => ((hz hg).2 a ha).symm) hx
  exact ⟨hg',fun a ha b hb => (he a ha b hb).symm⟩

end Michael.Internal
