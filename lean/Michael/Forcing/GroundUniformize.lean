module

public import Michael.Forcing.GroundOrdinalRecursion
public import Michael.Forcing.GroundWellOrder

/-!
# Uniform witnesses for a definable relation

Collection bounds a supply of witnesses. The first witness in a
well-order of this bound is selected by an internal function graph.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {n : ℕ}

theorem ground_uniformize (A : M) (φ : Code (n+2)) (v : Fin n → M)
    (h : ∀ x, belongs x A → ∃ y, φ.Realize default (Fin.snoc (Fin.snoc v x) y)) :
    ∃ f, functionOn f A ∧ ∀ x y, graphAt f x y →
      φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
  obtain ⟨B,hB⟩ := ground_collection A φ v h
  obtain ⟨R,hR⟩ := ground_wellOrder B
  obtain ⟨g,hg⟩ := ground_graph A B φ v
  have he (x y : M) : graphAt g x y ↔ belongs x A ∧ belongs y B ∧
      φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
    constructor
    · rintro ⟨p,hp,hp'⟩
      obtain ⟨u,hu,t,ht,hut,hpair⟩ := (hg p).mp hp
      obtain ⟨rfl,rfl⟩ := hp'.inj hpair
      exact ⟨hu,ht,hut⟩
    · rintro ⟨hx,hy,hr⟩
      obtain ⟨p,hp⟩ := pairCode_exists x y
      exact ⟨p,(hg p).mpr ⟨x,hx,y,hy,hr,hp⟩,hp⟩
  let ψ : Code 4 := graphAtF 0 2 3 ⊓ notQ (exQ (graphAtF 1 4 3 ⊓ graphAtF 0 2 4))
  have hψ (x y : M) : ψ.Realize default (Fin.snoc (Fin.snoc ![g,R] x) y) ↔
      graphAt g x y ∧ ¬∃ z, graphAt R z y ∧ graphAt g x z := by
    simp only [ψ,notQ,exQ,BoundedFormula.realize_not,BoundedFormula.realize_ex,
      BoundedFormula.realize_inf,realize_graphAt]
    rfl
  have total (x : M) (hx : belongs x A) :
      ∃! y, ψ.Realize default (Fin.snoc (Fin.snoc ![g,R] x) y) := by
    simp only [hψ]
    obtain ⟨D,hD⟩ := ground_separate B (graphAtF 0 1 2) ![g,x]
    have hd (y : M) : belongs y D ↔ graphAt g x y := by
      simp only [hD,realize_graphAt]
      exact ⟨And.right,fun e => ⟨((he x y).mp e).2.1,e⟩⟩
    obtain ⟨u,hu,hxu⟩ := hB x hx
    obtain ⟨y,hy,hm⟩ := hR.2.2.2 D (fun y hy => ((he x y).mp ((hd y).mp hy)).2.1)
      ⟨u,(hd u).mpr ((he _ _).mpr ⟨hx,hu,hxu⟩)⟩
    refine ⟨y,⟨(hd y).mp hy,?_⟩,?_⟩
    · rintro ⟨z,hzy,hxz⟩
      have hne : z ≠ y := by
        rintro rfl
        exact hR.2.1 _ hzy
      exact hR.2.1 _ (hR.2.2.1 _ _ _ hzy (hm _ ((hd _).mpr hxz) hne))
    · intro z hz
      by_contra hne
      exact hz.2 ⟨y,hm z ((hd _).mpr hz.1) hne,(hd y).mp hy⟩
  obtain ⟨Y,f,hf,hf'⟩ := ground_function A ψ ![g,R] total
  have H : functionOn f A := ⟨Y,hf.1⟩
  refine ⟨f,H,fun x y hxy => ?_⟩
  exact ((he x y).mp ((hψ x y).mp ((hf' x (H.domain hxy) y).mp hxy)).1).2.2

end Michael.Internal
