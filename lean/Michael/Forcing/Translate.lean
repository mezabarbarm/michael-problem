module

public import Michael.Forcing.Projection
public import Michael.Forcing.Evaluation

/-!
# Translation of names along complete homomorphisms

Coefficients and all descendants are mapped recursively. The translation
preserves the truth values of the whole syntactic Δ₀ fragment, including
set-bounded quantifiers. There is no preservation claim for unrestricted
quantifiers, since the later algebra may add new subsets.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory

namespace Michael.Forcing

universe u v w z

variable {B : Type u} {C : Type v} {D : Type w}
  [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
  (j : CompleteLatticeHom B C)

/-- Keep the same indexing tree, translate all coefficients. -/
def translate : BVSet.{z,u} B → BVSet.{z,v} C
  | .mk ι f b => .mk ι (fun i => translate (f i)) (fun i => j (b i))

theorem translate_comp (k : CompleteLatticeHom C D) (x : BVSet.{z,u} B) :
    translate (k.comp j) x = translate k (translate j x) := by
  induction x with
  | mk ι f b ih =>
    rw [translate, translate, translate]
    congr 1
    exact funext ih

theorem translate_check (x : PSet.{z}) :
    translate j (check x) = check x := by
  induction x with
  | mk ι f ih =>
    rw [check_mk, translate, check_mk]
    simp only [map_top, ih]

theorem translate_eq (x y : BVSet.{z,u} B) :
    (translate j x =ᴮ translate j y) = j (x =ᴮ y) := by
  induction x generalizing y with
  | mk ι f b ih =>
    cases y with
    | mk κ g c =>
      simp only [translate, bvEq_mk, himp_eq, map_inf, map_sup, map_compl',
        map_iInf, map_iSup, ih]

theorem translate_mem (x y : BVSet.{z,u} B) :
    (translate j x ∈ᴮ translate j y) = j (x ∈ᴮ y) := by
  cases y with
  | mk κ g c => simp only [translate, mem_mk, map_iSup, map_inf, translate_eq]

theorem translate_boundedExists (x : BVSet.{z,u} B)
    {f : BVSet.{z,u} B → B} {g : BVSet.{z,v} C → C}
    (h : ∀ y, g (translate j y) = j (f y)) :
    boundedExists (translate j x) g = j (boundedExists x f) := by
  cases x with
  | mk ι A b =>
    change (⨆ i : ι, j (b i) ⊓ g (translate j (A i))) = j (⨆ i : ι, b i ⊓ f (A i))
    simp only [map_iSup, map_inf, h]

theorem translate_boundedForall (x : BVSet.{z,u} B)
    {f : BVSet.{z,u} B → B} {g : BVSet.{z,v} C → C}
    (h : ∀ y, g (translate j y) = j (f y)) :
    boundedForall (translate j x) g = j (boundedForall x f) := by
  cases x with
  | mk ι A b =>
    change (⨅ i : ι, j (b i) ⇨ g (translate j (A i))) = j (⨅ i : ι, b i ⇨ f (A i))
    simp only [map_iInf, himp_eq, map_sup, map_compl', h]

variable {α : Type*} {n : ℕ}

theorem translate_evalTerm (t : Term (α ⊕ Fin n))
    (a : α → BVSet.{z,u} B) (b : Fin n → BVSet.{z,u} B) :
    evalTerm (Sum.elim (translate j ∘ a) (translate j ∘ b)) t =
      translate j (evalTerm (Sum.elim a b) t) := by
  cases t with
  | var i => cases i <;> rfl
  | func f => exact nomatch f

theorem translate_delta0 {φ : BoundedFormula α n} (hφ : BoundedFormula.IsDelta0 φ)
    (a : α → BVSet.{z,u} B) (b : Fin n → BVSet.{z,u} B) :
    truth φ (translate j ∘ a) (translate j ∘ b) = j (truth φ a b) := by
  induction hφ generalizing a with
  | falsum => exact (map_bot j).symm
  | equal t s => rw [truth_equal, truth_equal, translate_evalTerm, translate_evalTerm, translate_eq]
  | mem t s =>
    rw [BoundedFormula.mem, truth_mem, truth_mem]
    change (evalTerm (Sum.elim (translate j ∘ a) (translate j ∘ b)) t ∈ᴮ
      evalTerm (Sum.elim (translate j ∘ a) (translate j ∘ b)) s) =
      j (evalTerm (Sum.elim a b) t ∈ᴮ evalTerm (Sum.elim a b) s)
    rw [translate_evalTerm, translate_evalTerm, translate_mem]
  | imp _ _ ih ih' => simp only [truth_imp, ih, ih', himp_eq, map_sup, map_compl']
  | boundedExists t _ ih =>
    rw [BoundedFormula.truth_boundedExists_eq_boundedExists,
      BoundedFormula.truth_boundedExists_eq_boundedExists, translate_evalTerm]
    apply translate_boundedExists
    intro x
    rw [← Fin.comp_snoc]
    exact ih _ _
  | boundedForall t _ ih =>
    rw [BoundedFormula.truth_boundedForall_eq_boundedForall,
      BoundedFormula.truth_boundedForall_eq_boundedForall, translate_evalTerm]
    apply translate_boundedForall
    intro x
    rw [← Fin.comp_snoc]
    exact ih _ _

namespace Projection

open Completion

variable {P Q : Type u} [Preorder P] [Preorder Q] (π : Projection P Q)

/-- Evaluating a translated name at the final filter is the same as
evaluating the original name at its projected filter. -/
theorem evaluate_translate (G : Order.PFilter P) (x : External.Name Q) :
    PSet.Equiv (External.evaluate G (translate π.embedding x))
      (External.evaluate (π.push G) x) := by
  induction x with
  | mk ι A w ih =>
    rw [translate, External.evaluate, External.evaluate, PSet.equiv_iff]
    exact ⟨fun i => ⟨⟨i.val, π.accept_push.mpr i.property⟩, ih i.val⟩,
      fun i => ⟨⟨i.val, π.accept_push.mp i.property⟩, ih i.val⟩⟩

/-- Bounded truth computed over an earlier stage can be read in the
later completion at exactly the projected condition. -/
theorem forces_translate_iff (p : P) {φ : BoundedFormula α n}
    (hφ : BoundedFormula.IsDelta0 φ) (a : α → External.Name Q) (b : Fin n → External.Name Q) :
    Forces (value p) (truth φ (translate π.embedding ∘ a) (translate π.embedding ∘ b)) ↔
      Forces (value (π p)) (truth φ a b) := by
  rw [translate_delta0 π.embedding hφ, forces_embedding_iff]

end Projection

end Michael.Forcing
