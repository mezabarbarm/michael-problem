module

public import Michael.Forcing.GroundCheck
public import Michael.Forcing.GroundModelEntries

/-!
# Embedding the whole ground by checked names

The internal checking graph exists at every argument. Its value in
the quotient is injective, preserves and reflects membership, and has
transitive image. The embedding preserves and reflects ordinals.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t : M} {G : Set M}

noncomputable def forcingOrder.check (ho : forcingOrder P R t) (x : M) : GroundName P :=
  ⟨_,(checkedName_exists ho.2.2.2.1 x).choose_spec.is_name⟩

theorem forcingOrder.checked (ho : forcingOrder P R t) (x : M) :
    checkedName P t x (ho.check x).val := (checkedName_exists ho.2.2.2.1 x).choose_spec

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

noncomputable def embed (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (x : M) : hg.Extension ho.preorder := hg.interpret ho.preorder (ho.check x)

theorem embed_injective : Function.Injective (hg.embed ho) :=
  fun x y => (hg.checked_eq ho (ho.checked x) (ho.checked y)).mp

theorem embed_mem (x y : M) : belongs (hg.embed ho x) (hg.embed ho y) ↔ belongs x y :=
  hg.checked_mem ho (ho.checked x) (ho.checked y)

theorem belongs_embed_iff (u : hg.Extension ho.preorder) (y : M) :
    belongs u (hg.embed ho y) ↔ ∃ x, belongs x y ∧ u = hg.embed ho x := by
  rw [embed,hg.belongs_checked ho (ho.checked y)]
  constructor
  · rintro ⟨x,hxy,a,hx,rfl⟩
    exact ⟨x,hxy,(hg.checked_eq ho hx (ho.checked x)).mpr rfl⟩
  · rintro ⟨x,hxy,rfl⟩
    exact ⟨x,hxy,_,ho.checked x,rfl⟩

theorem embed_transitive (A : M) : transitiveSet (hg.embed ho A) ↔ transitiveSet A := by
  constructor
  · intro h x hx y hy
    exact (hg.embed_mem ho y A).mp (h _ ((hg.embed_mem ho x A).mpr hx)
      _ ((hg.embed_mem ho y x).mpr hy))
  · intro h u hu v hv
    obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho u A).mp hu
    obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff ho v x).mp hv
    exact (hg.embed_mem ho y A).mpr (h x hx y hy)

theorem embed_ordinal (A : M) : ordinalSet (hg.embed ho A) ↔ ordinalSet A := by
  unfold ordinalSet
  rw [hg.embed_transitive ho A]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    exact (hg.embed_transitive ho x).mp (h _ ((hg.embed_mem ho x A).mpr hx))
  · intro h u hu
    obtain ⟨x,hx,rfl⟩ := (hg.belongs_embed_iff ho u A).mp hu
    exact (hg.embed_transitive ho x).mpr (h x hx)

end GroundGeneric
end Michael.Internal
