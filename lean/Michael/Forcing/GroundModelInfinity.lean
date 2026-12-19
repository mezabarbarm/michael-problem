module

public import Michael.Forcing.GroundModelEmbedding
public import Michael.Forcing.GroundModelOmega
import all BooleanValuedAnalysis.SetTheory.ZF.Infinity

/-!
# Infinity in the generic extension

The image of an internal inductive set is inductive. No identification
of the natural numbers of the ground with the external natural numbers
is used.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.GroundGeneric

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t : M} {G : Set M}
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem embed_empty {e : M} (he : isEmptySet e) : isEmptySet (hg.embed ho e) := by
  intro u hu
  obtain ⟨x,hx,_⟩ := (hg.belongs_embed_iff ho u e).mp hu
  exact he x hx

theorem embed_successor {x y : M} (hy : isSuccessor x y) :
    isSuccessor (hg.embed ho x) (hg.embed ho y) := by
  intro u
  constructor
  · intro hu
    obtain ⟨z,hz,rfl⟩ := (hg.belongs_embed_iff ho u y).mp hu
    rcases (hy z).mp hz with hzx | rfl
    · exact .inl ((hg.embed_mem ho z x).mpr hzx)
    · exact .inr rfl
  · rintro (hu|rfl)
    · obtain ⟨z,hz,rfl⟩ := (hg.belongs_embed_iff ho u x).mp hu
      exact (hg.embed_mem ho z y).mpr ((hy z).mpr (.inl hz))
    · exact (hg.embed_mem ho x y).mpr ((hy x).mpr (.inr rfl))

theorem embed_inductive {A : M} (hA : inductiveSet A) : inductiveSet (hg.embed ho A) := by
  obtain ⟨⟨e,heA,he⟩,hs⟩ := hA
  refine ⟨⟨hg.embed ho e,(hg.embed_mem ho e A).mpr heA,hg.embed_empty ho he⟩,?_⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho u A).mp hu
  obtain ⟨y,hy,hy'⟩ := hs x hx
  exact ⟨hg.embed ho y,(hg.embed_mem ho y A).mpr hy,hg.embed_successor ho hy'⟩

theorem infinity_axiom : hg.Extension ho.preorder ⊨ ZF.infinity := by
  change (exQ (exQ (isEmptySetF 1 ⊓ belongsF 1 0) ⊓
    allQ (impQ (belongsF 1 0)
      (exQ (belongsF 2 0 ⊓ isSuccessorF 1 2))))).Realize
        (default : Empty → hg.Extension ho.preorder) default
  simp only [allQ, exQ, impQ, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_belongs,
    realize_isEmptySet, realize_isSuccessor]
  obtain ⟨A,hA⟩ := ground_inductive M
  obtain ⟨⟨e,heA,he⟩,hs⟩ := hg.embed_inductive ho hA
  exact ⟨hg.embed ho A,⟨e,he,heA⟩,hs⟩

end Michael.Internal.GroundGeneric
