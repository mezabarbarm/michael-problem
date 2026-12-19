module

public import Michael.Forcing.GroundFormulaRelations
import all BooleanValuedAnalysis.SetTheory.ZF.CollectionSchema

/-!
# Collection and definable graphs in a prescribed model

All defining predicates below are formulas in the membership language.
The resulting sets are elements of the given model, including when its
membership relation is externally ill-founded.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n k : ℕ}

private theorem realize_mem_terms (t s : Term (Fin n ⊕ Fin k))
    (v : Fin n → M) (w : Fin k → M) :
    (BooleanValued.SetTheory.BoundedFormula.mem t s).Realize v w ↔
      belongs (t.realize (Sum.elim v w)) (s.realize (Sum.elim v w)) := by
  change Structure.RelMap (L := language) Relation.mem
    (fun i => (![t,s] i).realize (Sum.elim v w)) ↔ _
  unfold belongs
  apply Iff.of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem realize_boundedForall_var (i : Fin k)
    (φ : language.BoundedFormula (Fin n) (k+1)) (v : Fin n → M) (w : Fin k → M) :
    (BooleanValued.SetTheory.BoundedFormula.boundedForall (.var (.inr i)) φ).Realize v w ↔
      ∀ x, belongs x (w i) → φ.Realize v (Fin.snoc w x) := by
  simp [BooleanValued.SetTheory.BoundedFormula.boundedForall,
    realize_mem_terms, _root_.FirstOrder.Language.Term.liftAt,
    show Fin.castAdd 1 i = i.castSucc from Fin.ext rfl]

private theorem realize_boundedExists_var (i : Fin k)
    (φ : language.BoundedFormula (Fin n) (k+1)) (v : Fin n → M) (w : Fin k → M) :
    (BooleanValued.SetTheory.BoundedFormula.boundedExists (.var (.inr i)) φ).Realize v w ↔
      ∃ x, belongs x (w i) ∧ φ.Realize v (Fin.snoc w x) := by
  simp [BooleanValued.SetTheory.BoundedFormula.boundedExists,
    realize_mem_terms, _root_.FirstOrder.Language.Term.liftAt,
    show Fin.castAdd 1 i = i.castSucc from Fin.ext rfl]

variable [hz : M ⊨ ZFC.theory]

theorem ground_collection_schema (A : M)
    (φ : language.BoundedFormula (Fin n) 2) (v : Fin n → M)
    (h : ∀ x, belongs x A → ∃ y, φ.Realize v ![x,y]) :
    ∃ D, ∀ x, belongs x A → ∃ y, belongs y D ∧ φ.Realize v ![x,y] := by
  have hax := hz.realize_of_mem (ZF.collectionAxiom φ) (ZFC.IsAxiom.zf (.collection φ))
  have hs := ground_universalClosure (ZF.collectionInstance φ) hax v
  change (BoundedFormula.all
    ((BooleanValued.SetTheory.BoundedFormula.boundedForall (.var (.inr (Fin.last 0)))
      (φ.liftAt 1 0).ex).imp
    ((BooleanValued.SetTheory.BoundedFormula.boundedForall
      (.var (.inr (Fin.last 0).castSucc))
      (BooleanValued.SetTheory.BoundedFormula.boundedExists
        (.var (.inr (Fin.last 1).castSucc)) (φ.liftAt 2 0))).ex))).Realize
      v (default : Fin 0 → M) at hs
  have hs := BoundedFormula.realize_all.mp hs A
  rw [BoundedFormula.realize_imp, realize_boundedForall_var] at hs
  have ha : ∀ x, belongs x A → (φ.liftAt 1 0).ex.Realize v
      (Fin.snoc (Fin.snoc (default : Fin 0 → M) A) x) := by
    intro x hx
    obtain ⟨y,hy⟩ := h x hx
    apply BoundedFormula.realize_ex.mpr
    refine ⟨y, ?_⟩
    rw [BoundedFormula.realize_liftAt (Nat.zero_le 2)]
    convert hy using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨D,hD⟩ := BoundedFormula.realize_ex.mp (hs ha)
  rw [realize_boundedForall_var] at hD
  refine ⟨D, fun x hx => ?_⟩
  obtain ⟨y,hy,hφ⟩ := realize_boundedExists_var _ _ _ _ |>.mp (hD x hx)
  refine ⟨y,hy,?_⟩
  rw [BoundedFormula.realize_liftAt (Nat.zero_le 2)] at hφ
  convert hφ using 1
  funext i
  fin_cases i <;> rfl

/-- Collection for a formula whose last two variables are input and output. -/
theorem ground_collection (A : M) (φ : Code (n+2)) (v : Fin n → M)
    (h : ∀ x, belongs x A → ∃ y,
      φ.Realize default (Fin.snoc (Fin.snoc v x) y)) :
    ∃ D, ∀ x, belongs x A → ∃ y, belongs y D ∧
      φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
  let f : Empty ⊕ Fin (n+2) → Fin n ⊕ Fin 2 :=
    Sum.elim Empty.elim (Fin.lastCases (.inr 1) (Fin.lastCases (.inr 0) Sum.inl))
  let ψ := _root_.FirstOrder.Language.BoundedFormula.relabel (n := 2) f φ.toFormula
  have hψ (x y : M) : ψ.Realize v ![x,y] ↔
      φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
    unfold ψ
    rw [BoundedFormula.realize_relabel]
    simp only [Subsingleton.elim (_ ∘ (Fin.natAdd 2 : Fin 0 → Fin 2)) default]
    rw [← Formula.Realize, BoundedFormula.realize_toFormula]
    apply Iff.of_eq
    congr 1
    · exact Subsingleton.elim _ _
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [f]
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [f]
  obtain ⟨D,hD⟩ := ground_collection_schema A ψ v (fun x hx => by
    obtain ⟨y,hy⟩ := h x hx
    exact ⟨y,(hψ x y).mpr hy⟩)
  refine ⟨D, fun x hx => ?_⟩
  obtain ⟨y,hy,hφ⟩ := hD x hx
  exact ⟨y,hy,(hψ x y).mp hφ⟩

private def graphPredicateBody (φ : Code (n+2)) : Code (n+5) :=
  let b : Fin (n+2) → Fin (n+5) :=
    Fin.snoc (Fin.snoc
      (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n+3)).castSucc) (Fin.last (n+4))
  _root_.FirstOrder.Language.BoundedFormula.relabel (n := n+5)
    (Sum.map id b) φ.toFormula

omit hz in
private theorem realize_graphPredicateBody (φ : Code (n+2)) (v : Fin n → M)
    (A B p x y : M) :
    (graphPredicateBody φ).Realize default
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v A) B) p) x) y) ↔
        φ.Realize default (Fin.snoc (Fin.snoc v x) y) := by
  unfold graphPredicateBody
  rw [BoundedFormula.realize_relabel]
  simp only [Subsingleton.elim (_ ∘ (Fin.natAdd (n+5) : Fin 0 → Fin (n+5))) default]
  rw [← Formula.Realize, BoundedFormula.realize_toFormula]
  apply Iff.of_eq
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- A definable subrelation of A × B has a graph inside the given model. -/
theorem ground_graph (A B : M) (φ : Code (n+2)) (v : Fin n → M) :
    ∃ f, ∀ p, belongs p f ↔ ∃ x, belongs x A ∧ ∃ y, belongs y B ∧
      φ.Realize default (Fin.snoc (Fin.snoc v x) y) ∧ pairCode p x y := by
  obtain ⟨D,hD⟩ := ground_pair_bound A B
  obtain ⟨f,hf⟩ := ground_separate D
    (exQ (belongsF (Fin.last (n+3)) (Fin.last n).castSucc.castSucc.castSucc ⊓
      exQ (belongsF (Fin.last (n+4)) (Fin.last (n+1)).castSucc.castSucc.castSucc ⊓
        (graphPredicateBody φ ⊓ pairCodeF (Fin.last (n+2)).castSucc.castSucc
          (Fin.last (n+3)).castSucc (Fin.last (n+4))))))
    (Fin.snoc (Fin.snoc v A) B)
  simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_pairCode, realize_graphPredicateBody,
    Fin.snoc_last, Fin.snoc_castSucc] at hf
  refine ⟨f, fun p => ?_⟩
  constructor
  · exact fun hp => ((hf p).mp hp).2
  · rintro ⟨x,hx,y,hy,hφ,hxy⟩
    exact (hf p).mpr ⟨hD x hx y hy p hxy,x,hx,y,hy,hφ,hxy⟩

end Michael.Internal
