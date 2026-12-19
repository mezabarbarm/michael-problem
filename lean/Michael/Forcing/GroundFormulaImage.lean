module

public import Michael.Forcing.GroundReplacement

/-!
# Exact images in a ground structure

A bound given by Collection suffices for the image of a definable
function. Separation removes elements of the bound that do not arise
as a value. All parameters and the function graph are internal.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundImageTest (φ : Code (n+2)) : Code (n+3) :=
  let b : Fin (n+2) → Fin (n+3) :=
    Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc)
      (Fin.last (n+2))) (Fin.last (n+1)).castSucc
  _root_.FirstOrder.Language.BoundedFormula.relabel (n := n+3)
    (Sum.map id b) φ.toFormula

private theorem realize_imageTest (φ : Code (n+2)) (v : Fin n → M) (A y x : M) :
    (groundImageTest φ).Realize default (Fin.snoc (Fin.snoc (Fin.snoc v A) y) x) ↔
      φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
  unfold groundImageTest
  rw [BoundedFormula.realize_relabel]
  simp only [Subsingleton.elim (_ ∘ (Fin.natAdd (n+3) : Fin 0 → Fin (n+3))) default]
  rw [← Formula.Realize, BoundedFormula.realize_toFormula]
  apply Iff.of_eq
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

/-- The range predicate in a context extended by A and the proposed output. -/
def groundImageFormula (φ : Code (n+2)) : Code (n+2) :=
  exQ (belongsF (Fin.last (n+2)) (Fin.last n).castSucc.castSucc ⊓ groundImageTest φ)

theorem realize_groundImageFormula (φ : Code (n+2)) (v : Fin n → M) (A y : M) :
    (groundImageFormula φ).Realize default (Fin.snoc (Fin.snoc v A) y) ↔
      ∃ x, belongs x A ∧ φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
  simp only [groundImageFormula, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_imageTest, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

private theorem separate_image (A D : M) (φ : Code (n+2)) (v : Fin n → M) :
    ∃ B, ∀ y, belongs y B ↔ belongs y D ∧
      ∃ x, belongs x A ∧ φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
  obtain ⟨B,hB⟩ := ground_separate D (groundImageFormula φ) (Fin.snoc v A)
  exact ⟨B,fun y => (hB y).trans (and_congr_right fun _ => realize_groundImageFormula φ v A y)⟩

/-- The exact image of a definable function is a ground set. -/
theorem ground_image (A : M) (φ : Code (n+2)) (v : Fin n → M)
    (h : ∀ x, belongs x A → ∃! y, φ.Realize default (Fin.snoc (Fin.snoc v x) y)) :
    ∃ B, ∀ y, belongs y B ↔ ∃ x, belongs x A ∧
      φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
  obtain ⟨D,hD⟩ := ground_collection A φ v (fun x hx => (h x hx).exists)
  obtain ⟨B,hB⟩ := separate_image A D φ v
  refine ⟨B, fun y => (hB y).trans ⟨And.right,fun hy => ⟨?_,hy⟩⟩⟩
  obtain ⟨x,hx,hφ⟩ := hy
  obtain ⟨z,hz,hφ'⟩ := hD x hx
  exact (h x hx).unique hφ' hφ ▸ hz

/-- Replacement with a graph and its exact range. -/
theorem ground_function (A : M) (φ : Code (n+2)) (v : Fin n → M)
    (h : ∀ x, belongs x A → ∃! y, φ.Realize default (Fin.snoc (Fin.snoc v x) y)) :
    ∃ B f, surjectiveGraph f A B ∧ ∀ x, belongs x A → ∀ y,
      graphAt f x y ↔ φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
  obtain ⟨B,hB⟩ := ground_image A φ v h
  obtain ⟨f,hf⟩ := ground_graph A B φ v
  have hgraph : ∀ x, belongs x A → ∀ y,
      graphAt f x y ↔ φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
    intro x hx y
    constructor
    · rintro ⟨p,hp,hpair⟩
      obtain ⟨u,_,w,_,hφ,hpair'⟩ := (hf p).mp hp
      obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
      exact hφ
    · intro hφ
      obtain ⟨p,hp⟩ := pairCode_exists x y
      exact ⟨p,(hf p).mpr ⟨x,hx,y,(hB y).mpr ⟨x,hx,hφ⟩,hφ,hp⟩,hp⟩
  refine ⟨B,f,⟨⟨?_,?_⟩,?_⟩,hgraph⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,_,hxy⟩ := (hf p).mp hp
    exact ⟨x,hx,y,hy,hxy⟩
  · intro x hx
    obtain ⟨y,hy,hu⟩ := h x hx
    exact ⟨y,(hB y).mpr ⟨x,hx,hy⟩,(hgraph x hx y).mpr hy,
      fun z hz => hu z ((hgraph x hx z).mp hz)⟩
  · intro y hy
    obtain ⟨x,hx,hφ⟩ := (hB y).mp hy
    exact ⟨x,hx,(hgraph x hx y).mpr hφ⟩

end Michael.Internal
