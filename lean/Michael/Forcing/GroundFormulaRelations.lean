module

public import Michael.Forcing.GroundModel
import all BooleanValuedAnalysis.SetTheory.ZF.PowersetAxiom

/-!
# Internal tables for three-place predicates

Separation applies to a definable
test on a set of encoded triples bounded by iterated power sets.
No external completeness of the internal power sets is assumed.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ} [hz : M ⊨ ZFC.theory]

theorem ground_powerset (A : M) : ∃ D, ∀ x, belongs x D ↔ isSubset x A := by
  have h := hz.realize_of_mem ZF.powerset (ZFC.IsAxiom.zf .powerset)
  change (allQ (exQ (allQ (iffQ (belongsF (Fin.last 2) (Fin.last 1).castSucc)
    (isSubsetF (Fin.last 2) (Fin.last 0).castSucc.castSucc))))).Realize
    (default : Empty → M) (default : Fin 0 → M) at h
  simp only [allQ, exQ, iffQ, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, realize_belongs, realize_isSubset,
    Fin.snoc_last, Fin.snoc_castSucc] at h
  exact h A

/-- A ground set bounding all ordered pairs with the given domains. -/
theorem ground_pair_bound (A B : M) :
    ∃ D, ∀ x, belongs x A → ∀ y, belongs y B → ∀ z, pairCode z x y → belongs z D := by
  obtain ⟨S,hS⟩ := ground_union₂ A B
  obtain ⟨T,hT⟩ := ground_powerset S
  obtain ⟨D,hD⟩ := ground_powerset T
  refine ⟨D, fun x hx y hy z hz => (hD z).mpr fun w hw => (hT w).mpr ?_⟩
  intro t ht
  apply (hS t).mpr
  rcases (hz w).mp hw with hs|hd
  · exact .inl ((hs t).mp ht ▸ hx)
  · rcases (hd t).mp ht with rfl|rfl
    · exact .inl hx
    · exact .inr hy

/-- Insert a coordinate before the last three variables of φ. The extra
coordinate is for the set encoding the three variables as a tuple. -/
private def insertTriple (φ : Code (n+3)) : Code (n+4) :=
  let b : Fin (n+3) → Fin (n+4) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n+1)).castSucc.castSucc) (Fin.last (n+2)).castSucc) (Fin.last (n+3))
  _root_.FirstOrder.Language.BoundedFormula.relabel (n := n+4)
    (Sum.map id b) φ.toFormula

omit hz in
private theorem realize_insertTriple (φ : Code (n+3)) (v : Fin n → M) (a p x y : M) :
    (insertTriple φ).Realize default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) p) x) y) ↔
      φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc v p) x) y) := by
  unfold insertTriple
  rw [BoundedFormula.realize_relabel]
  simp only [Subsingleton.elim (_ ∘ (Fin.natAdd (n+4) : Fin 0 → Fin (n+4))) default]
  rw [← Formula.Realize, BoundedFormula.realize_toFormula]
  apply Iff.of_eq
  congr 1
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp
    refine Fin.lastCases ?_ (fun l => ?_) k <;> simp

private def tripleF (a p x y : Fin n) : Code n :=
  exQ (pairCodeF (Fin.last n) x.castSucc y.castSucc ⊓
    pairCodeF a.castSucc p.castSucc (Fin.last n))

omit hz in
private theorem realize_triple (a p x y : Fin n) (v : Fin n → M) :
    (tripleF a p x y).Realize default v ↔
      ∃ z, pairCode z (v x) (v y) ∧ pairCode (v a) (v p) z := by
  simp only [tripleF, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_pairCode, Fin.snoc_last, Fin.snoc_castSucc]

/-- A definable relation on P × U × U has a table *inside* the model.
Only the values of the table on that domain are specified. -/
theorem ground_table (P U : M) (φ : Code (n + 3)) (v : Fin n → M) :
    ∃ A, ∀ p, belongs p P → ∀ x, belongs x U → ∀ y, belongs y U →
      (atomLookup A p x y ↔ φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc v p) x) y)) := by
  obtain ⟨B,hB⟩ := ground_pair_bound U U
  obtain ⟨D,hD⟩ := ground_pair_bound P B
  obtain ⟨A,hA⟩ := ground_separate D
    (exQ (exQ (exQ (tripleF (Fin.last n).castSucc.castSucc.castSucc
      (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc (Fin.last (n+3)) ⊓
        insertTriple φ)))) v
  simp only [exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_triple, Fin.snoc_last, Fin.snoc_castSucc, realize_insertTriple] at hA
  refine ⟨A, fun p hp x hx y hy => ?_⟩
  constructor
  · rintro ⟨z,hz,a,ha,ha'⟩
    obtain ⟨_,p',x',y',⟨z',hz',ha''⟩,hφ⟩ := (hA a).mp ha
    obtain ⟨rfl,rfl⟩ := ha'.inj ha''
    obtain ⟨rfl,rfl⟩ := hz.inj hz'
    exact hφ
  · intro hφ
    obtain ⟨z,hz⟩ := pairCode_exists x y
    obtain ⟨a,ha⟩ := pairCode_exists p z
    exact ⟨z,hz,a,(hA a).mpr ⟨hD p hp z (hB x hx y hy z hz) a ha,
      p,x,y,⟨z,hz,ha⟩,hφ⟩,ha⟩

theorem namePool.child_mem {P U x z s : M} (h : namePool U P)
    (hx : belongs x U) (hg : graphAt x z s) : belongs z U := by
  obtain ⟨a,ha,haz⟩ := hg
  obtain ⟨z',hz',s',_,haz'⟩ := h x hx a ha
  exact (haz.inj haz').1.symm ▸ hz'

end Michael.Internal
