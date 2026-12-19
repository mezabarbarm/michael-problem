module

public import Michael.Forcing.GroundFormulaCollection
import all Michael.Forcing.GroundReplacement
import all BooleanValuedAnalysis.SetTheory.ZF.CollectionSchema
import all BooleanValuedAnalysis.SetTheory.ZF.ReplacementSchema

/-!
# Collection and Replacement in the generic extension

The range bound for an arbitrary two-place formula gives Collection.
If the relation is functional, the same bound is its exact image.
We check the closed schema instances of the object theory.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {n k : ℕ}

def groundCode₂ (φ : language.BoundedFormula (Fin n) 2) : Code (n+2) :=
  _root_.FirstOrder.Language.BoundedFormula.relabel (n := n+2) (β := Empty)
    (Sum.elim (fun i => Sum.inr i.castSucc.castSucc)
      (fun i => Sum.inr (Fin.cases (Fin.last n).castSucc (fun _ => Fin.last (n+1)) i)))
    φ.toFormula

theorem realize_groundCode₂ (φ : language.BoundedFormula (Fin n) 2)
    (v : Fin n → M) (x y : M) :
    (groundCode₂ φ).Realize default (Fin.snoc (Fin.snoc v x) y) ↔ φ.Realize v ![x,y] := by
  unfold groundCode₂
  rw [BoundedFormula.realize_relabel]
  simp only [Subsingleton.elim (_ ∘ (Fin.natAdd (n+2) : Fin 0 → Fin (n+2))) default]
  rw [← Formula.Realize, BoundedFormula.realize_toFormula]
  apply Iff.of_eq
  congr 1
  · funext i
    simp
  · funext i
    fin_cases i <;> simp
    exact Fin.snoc_last _ _

private theorem realize_pairFormula (φ : language.BoundedFormula (Fin n) 2)
    (i j : Fin k) (v : Fin n → M) (w : Fin k → M) :
    (ZF.pairFormula φ i j).Realize v w ↔ φ.Realize v ![w i,w j] := by
  unfold ZF.pairFormula
  rw [BoundedFormula.realize_relabel]
  simp only [Subsingleton.elim (_ ∘ (Fin.natAdd k : Fin 0 → Fin k)) default]
  rw [← Formula.Realize, BoundedFormula.realize_toFormula]
  apply Iff.of_eq
  congr 1
  funext r
  fin_cases r <;> rfl

private theorem collection_axiom_of_sets (φ : language.BoundedFormula (Fin n) 2)
    (h : ∀ (v : Fin n → M) (A : M), (∀ x, belongs x A → ∃ y, φ.Realize v ![x,y]) →
      ∃ B, ∀ x, belongs x A → ∃ y, belongs y B ∧ φ.Realize v ![x,y]) :
    M ⊨ ZF.collectionAxiom φ := by
  apply ground_close
  intro v
  change (BoundedFormula.all
    ((BooleanValued.SetTheory.BoundedFormula.boundedForall (.var (.inr (Fin.last 0)))
      (φ.liftAt 1 0).ex).imp
    ((BooleanValued.SetTheory.BoundedFormula.boundedForall
      (.var (.inr (Fin.last 0).castSucc))
      (BooleanValued.SetTheory.BoundedFormula.boundedExists
        (.var (.inr (Fin.last 1).castSucc)) (φ.liftAt 2 0))).ex))).Realize
      v (default : Fin 0 → M)
  apply BoundedFormula.realize_all.mpr
  intro A
  rw [BoundedFormula.realize_imp, realize_boundedForall_var]
  intro ht
  have ht' : ∀ x, belongs x A → ∃ y, φ.Realize v ![x,y] := by
    intro x hx
    obtain ⟨y,hy⟩ := BoundedFormula.realize_ex.mp (ht x hx)
    rw [BoundedFormula.realize_liftAt (Nat.zero_le 2)] at hy
    refine ⟨y,?_⟩
    convert hy using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨B,hB⟩ := h v A ht'
  refine BoundedFormula.realize_ex.mpr ⟨B,?_⟩
  rw [realize_boundedForall_var]
  intro x hx
  obtain ⟨y,hy,hφ⟩ := hB x hx
  rw [realize_boundedExists_var]
  refine ⟨y,hy,?_⟩
  rw [BoundedFormula.realize_liftAt (Nat.zero_le 2)]
  convert hφ using 1
  funext i
  fin_cases i <;> rfl

private theorem replacement_axiom_of_sets (φ : language.BoundedFormula (Fin n) 2)
    (h : ∀ (v : Fin n → M) (A : M), (∀ x, belongs x A → ∃! y, φ.Realize v ![x,y]) →
      ∃ B, ∀ y, belongs y B ↔ ∃ x, belongs x A ∧ φ.Realize v ![x,y]) :
    M ⊨ ZF.replacementAxiom φ := by
  apply ground_close
  intro v
  rw [Formula.Realize]
  apply BoundedFormula.realize_all.mpr
  intro A
  rw [BoundedFormula.realize_imp]
  intro ha
  obtain ⟨ht,hf⟩ := BoundedFormula.realize_inf.mp ha
  change (BooleanValued.SetTheory.BoundedFormula.boundedForall (.var (.inr (Fin.last 0)))
    (ZF.pairFormula φ 1 2).ex).Realize v (Fin.snoc (default : Fin 0 → M) A) at ht
  change (BooleanValued.SetTheory.BoundedFormula.boundedForall (.var (.inr (Fin.last 0)))
    (BoundedFormula.all (BoundedFormula.all
      (((ZF.pairFormula φ 1 2) ⊓ (ZF.pairFormula φ 1 3)).imp
        (.equal (.var (.inr 2)) (.var (.inr 3))))))).Realize
          v (Fin.snoc (default : Fin 0 → M) A) at hf
  simp only [realize_boundedForall_var, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp, realize_pairFormula] at ht hf
  have ht' : ∀ x, belongs x A → ∃ y, φ.Realize v ![x,y] := ht
  have hf' : ∀ x, belongs x A → ∀ y z, (φ.Realize v ![x,y] ∧ φ.Realize v ![x,z]) → y = z := hf
  have hu : ∀ x, belongs x A → ∃! y, φ.Realize v ![x,y] := by
    intro x hx
    obtain ⟨y,hy⟩ := ht' x hx
    exact ⟨y,hy,fun z hz => hf' x hx z y ⟨hz,hy⟩⟩
  obtain ⟨B,hB⟩ := h v A hu
  refine BoundedFormula.realize_ex.mpr ⟨B,BoundedFormula.realize_all.mpr fun y => ?_⟩
  apply BoundedFormula.realize_iff.mpr
  let w : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M) A) B) y
  change (BooleanValued.SetTheory.BoundedFormula.mem (.var (.inr 2)) (.var (.inr 1))).Realize v w ↔
    (BooleanValued.SetTheory.BoundedFormula.boundedExists (.var (.inr 0))
      (ZF.pairFormula φ 3 2)).Realize v w
  simp only [realize_mem_terms, realize_boundedExists_var, realize_pairFormula]
  exact hB y

namespace GroundGeneric
variable [M ⊨ ZFC.theory] {P R : M} {G : Set M}
variable (hg : GroundGeneric P R G) (ho : preorderOn P R)
include hg ho

/-- Every closed Collection instance holds for the generic quotient. -/
theorem collection_axiom (φ : language.BoundedFormula (Fin n) 2) :
    hg.Extension ho ⊨ ZF.collectionAxiom φ := by
  apply collection_axiom_of_sets
  intro v A ht
  obtain ⟨B,hB,_⟩ := hg.collecting_range ho A (groundCode₂ φ) v
  simp only [realize_groundCode₂] at hB
  exact ⟨B,fun x hx => hB x hx (ht x hx)⟩

/-- For a functional relation every output agrees with the collected
witness for its input, so the collecting set equals the exact range. -/
theorem replacement_axiom (φ : language.BoundedFormula (Fin n) 2) :
    hg.Extension ho ⊨ ZF.replacementAxiom φ := by
  apply replacement_axiom_of_sets
  intro v A h
  obtain ⟨B,hB,hR⟩ := hg.collecting_range ho A (groundCode₂ φ) v
  simp only [realize_groundCode₂] at hB hR
  refine ⟨B,fun y => ⟨hR y,?_⟩⟩
  rintro ⟨x,hx,hy⟩
  obtain ⟨z,hz,hφ⟩ := hB x hx ⟨y,hy⟩
  exact (h x hx).unique hφ hy ▸ hz

end GroundGeneric
end Michael.Internal
