module

public import Michael.Forcing.GroundFormulaImage

/-!
# Comparing sizes by internal graphs

The constructor for embeddings takes a defining formula, including the
parameters used by its realization. Thus the graph assembled here is an
element of the given structure even for nonstandard models.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ} {A B C D f x y z : M}

theorem functionGraph.single (hf : functionGraph f A B) (hx : belongs x A)
    (hy : graphAt f x y) (hz : graphAt f x z) : y = z := by
  obtain ⟨_,_,_,hu⟩ := hf.2 x hx
  exact (hu y hy).trans (hu z hz).symm

theorem functionGraph.value (hf : functionGraph f A B) (hx : belongs x A)
    (hy : graphAt f x y) : belongs y B := by
  obtain ⟨_,h,_,hu⟩ := hf.2 x hx
  exact (hu y hy).symm ▸ h

theorem functionGraph.widen (hf : functionGraph f A B) (h : isSubset B C) :
    functionGraph f A C := by
  constructor
  · intro p hp
    obtain ⟨x,hx,y,hy,hp⟩ := hf.1 p hp
    exact ⟨x,hx,y,h y hy,hp⟩
  · intro x hx
    obtain ⟨y,hy,he,hu⟩ := hf.2 x hx
    exact ⟨y,h y hy,he,hu⟩

theorem embeds.weaken (h : embeds A B) (hle : isSubset B C) : embeds A C := by
  obtain ⟨f,hf,hi⟩ := h
  exact ⟨f,hf.widen hle,hi⟩

variable [M ⊨ ZFC.theory]

/-- Build an internal injection with a definable graph. The semantic
relation is used only via its agreement with the supplied formula. -/
theorem ground_injection (A B : M) (φ : Code (n+2)) (v : Fin n → M)
    (r : M → M → Prop)
    (hr : ∀ x y, φ.Realize default (Fin.snoc (Fin.snoc v x) y) ↔ r x y)
    (ht : ∀ x, belongs x A → ∃! y, r x y)
    (hb : ∀ x, belongs x A → ∀ y, r x y → belongs y B)
    (hi : ∀ x, belongs x A → ∀ y, belongs y A → ∀ z, r x z → r y z → x = y) :
    embeds A B := by
  obtain ⟨D,f,hf,h⟩ := ground_function A φ v (fun x hx => by
    simp only [hr]
    exact ht x hx)
  simp only [hr] at h
  have hd : isSubset D B := by
    intro y hy
    obtain ⟨x,hx,he⟩ := hf.2 y hy
    exact hb x hx y ((h x hx y).mp he)
  have dom : ∀ x y, graphAt f x y → belongs x A := by
    rintro x y ⟨p,hp,hp'⟩
    obtain ⟨i,hi,_,_,he⟩ := hf.1.1 _ hp
    exact (hp'.inj he).1.symm ▸ hi
  refine ⟨f,hf.1.widen hd,?_⟩
  rintro x y z ⟨hx,hy⟩
  have hxa := dom x z hx
  have hya := dom y z hy
  exact hi x hxa y hya z ((h x hxa z).mp hx) ((h y hya z).mp hy)

theorem embeds.of_subset (hle : isSubset D A) (h : embeds A B) : embeds D B := by
  obtain ⟨f,hf,hi⟩ := h
  refine ground_injection D B (graphAtF 0 1 2) ![f] (graphAt f)
    (fun _ _ => realize_graphAt _ _ _ _ _) ?_
    (fun x hx _ hy => hf.value (hle x hx) hy) (fun x _ y _ z h₁ h₂ => hi x y z ⟨h₁,h₂⟩)
  intro x hx
  obtain ⟨y,_,hy,hu⟩ := hf.2 x (hle x hx)
  exact ⟨y,hy,hu⟩

theorem embeds.refl (A : M) : embeds A A := by
  refine ground_injection A A (sameF 0 1) (default : Fin 0 → M) Eq
    (fun _ _ => realize_same _ _ _ _) (fun x _ => ⟨x,rfl,fun _ h => h.symm⟩)
    (fun _ hx _ he => he ▸ hx) (fun _ _ _ _ _ h k => h.trans k.symm)

theorem embeds.subset (hle : isSubset A B) : embeds A B :=
  (embeds.refl A).weaken hle

theorem embeds.trans (h : embeds A B) (k : embeds B C) : embeds A C := by
  obtain ⟨f,hf,hfi⟩ := h
  obtain ⟨g,hg,hgi⟩ := k
  refine ground_injection A C (exQ (graphAtF 0 2 4 ⊓ graphAtF 1 4 3)) ![f,g]
    (fun x z => ∃ y, graphAt f x y ∧ graphAt g y z) ?_ ?_ ?_ ?_
  · intro x z
    simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_graphAt]
    rfl
  · intro x hx
    obtain ⟨y,hy,hxy,hu⟩ := hf.2 x hx
    obtain ⟨z,_,hyz,hv⟩ := hg.2 y hy
    refine ⟨z,⟨y,hxy,hyz⟩,?_⟩
    rintro z' ⟨y',hxy',hyz'⟩
    exact hv z' (hu y' hxy' ▸ hyz')
  · rintro x hx z ⟨y,hxy,hyz⟩
    exact hg.value (hf.value hx hxy) hyz
  · rintro x _ x' _ z ⟨y,hxy,hyz⟩ ⟨y',hxy',hyz'⟩
    exact hfi _ _ _ ⟨hxy,(hgi _ _ _ ⟨hyz',hyz⟩) ▸ hxy'⟩

end Michael.Internal
