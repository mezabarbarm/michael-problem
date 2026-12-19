module

public import Michael.Combinatorics.LaverGraph
public import Michael.First.Codes
import all BooleanValuedAnalysis.SetTheory.ZF.Powerset
import all BooleanValuedAnalysis.SetTheory.ZF.Separation

/-!
# Boolean names of functions from the naturals to the naturals

A graph is a Boolean set of Kuratowski pairs of checked von Neumann
ordinals. The family of all such graphs has arbitrary-name membership
given by the subset, totality and uniqueness clauses.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.Forcing
open Michael.Ultra.Laver (graphDigit on_iSup on_iInf)

namespace Michael.First

variable {C : Type} [CompleteBooleanAlgebra C]

abbrev DigitName (C : Type) [CompleteBooleanAlgebra C] :=
  {d : ℕ → ℕ → C // ∀ i, Partition (d i)}

noncomputable def natPair (C : Type) [CompleteBooleanAlgebra C] (k n : ℕ) :
    BVSet.{0,0} C :=
  ordered (check (k : Ordinal.{0}).toPSet) (check (n : Ordinal.{0}).toPSet)

noncomputable def graph (d : ℕ → ℕ → C) : BVSet.{0,0} C :=
  BVSet.mk (ℕ × ℕ) (fun p => natPair C p.1 p.2) (fun p => d p.1 p.2)

theorem nat_eq_bot {i k : ℕ} (hne : i ≠ k) :
    (check (𝔹 := C) (i : Ordinal.{0}).toPSet =ᴮ check (k : Ordinal.{0}).toPSet) = ⊥ :=
  check_bvEq_bot_of_not_equiv fun h =>
    hne (Nat.cast_injective (R := Ordinal.{0}) (Ordinal.toZFSet_injective (ZFSet.eq.mpr h)))

theorem graph_digit (d : ℕ → ℕ → C) (i k : ℕ) : graphDigit (graph d) i k = d i k := by
  rw [graphDigit,graph,mem_mk]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨j,n⟩
    simp only [natPair,bvEq_ordered]
    by_cases hij : i = j
    · subst j
      by_cases hkn : k = n
      · subst n
        exact inf_le_left
      · rw [nat_eq_bot hkn, inf_bot_eq, inf_bot_eq]
        exact bot_le
    · rw [nat_eq_bot hij, bot_inf_eq, inf_bot_eq]
      exact bot_le
  · apply le_iSup_of_le (i,k)
    simp [natPair]

noncomputable def graphSpace (C : Type) [CompleteBooleanAlgebra C] : BVSet.{0,0} C :=
  BVSet.mk (DigitName C) (fun d => graph d.val) (fun _ => ⊤)

noncomputable def allPairs (C : Type) [CompleteBooleanAlgebra C] : BVSet.{0,0} C :=
  graph (fun _ _ => ⊤)

theorem graph_mem (d : DigitName C) : (graph d.val ∈ᴮ graphSpace C) = ⊤ := by
  rw [graphSpace,mem_mk]
  exact top_unique (le_iSup_of_le d (le_inf le_rfl (bvEq_refl _).ge))

theorem graph_subset (x : BVSet.{0,0} C) :
    (x ∈ᴮ graphSpace C) ≤ subsetValue x (allPairs C) := by
  rw [subsetValue_eq_iInf_mem]
  apply le_iInf
  intro z
  rw [le_himp_iff, graphSpace,mem_mk, iSup_inf_eq]
  apply iSup_le
  intro d
  rw [top_inf_eq]
  apply (mem_congr_right _ _ _).trans
  rw [graph, allPairs, graph, mem_mk, mem_mk]
  exact iSup_mono fun _ => inf_le_inf le_top le_rfl

theorem graph_total (x : BVSet.{0,0} C) (i : ℕ) :
    (x ∈ᴮ graphSpace C) ≤ ⨆ k, graphDigit x i k := by
  rw [graphSpace,mem_mk]
  apply iSup_le
  intro d
  have h : (graph d.val =ᴮ x) ⊓ (⨆ k, graphDigit (graph d.val) i k) ≤
      ⨆ k, graphDigit x i k := on_iSup fun _ => mem_congr_right _ _ _
  simp only [graph_digit, (d.property i).1, inf_top_eq] at h
  rw [top_inf_eq,bvEq_symm]
  exact h

theorem graph_unique (x : BVSet.{0,0} C) (i : ℕ) {m n : ℕ} (hne : m ≠ n) :
    (x ∈ᴮ graphSpace C) ⊓ (graphDigit x i m ⊓ graphDigit x i n) = ⊥ := by
  rw [graphSpace,mem_mk,iSup_inf_eq,iSup_eq_bot]
  intro d
  rw [top_inf_eq]
  apply bot_unique
  calc
    _ ≤ graphDigit (graph d.val) i m ⊓ graphDigit (graph d.val) i n :=
      le_inf ((inf_le_inf le_rfl inf_le_left).trans (mem_congr_right _ _ _))
        ((inf_le_inf le_rfl inf_le_right).trans (mem_congr_right _ _ _))
    _ = ⊥ := by rw [graph_digit,graph_digit,(d.property i).2 _ _ hne]

/-- Extend a family that is functional and total on r to partitions on
the unit, with an arbitrary default outside r. -/
theorem extend_digits {r : C} (d : ℕ → ℕ → C)
    (ht : ∀ i, r ≤ ⨆ k, d i k)
    (hu : ∀ i m n, m ≠ n → r ⊓ (d i m ⊓ d i n) = ⊥) :
    ∃ e : DigitName C, ∀ i k, r ⊓ d i k = r ⊓ e.val i k := by
  let e (i k : ℕ) := (r ⊓ d i k) ⊔ (if k = 0 then rᶜ else ⊥)
  have hp (i : ℕ) : Partition (e i) := by
    constructor
    · apply top_unique
      rw [← sup_compl_eq_top (x := r)]
      apply sup_le
      · calc
          r = r ⊓ ⨆ k, d i k := (inf_eq_left.mpr (ht i)).symm
          _ ≤ ⨆ k, e i k := by rw [inf_iSup_eq]; exact iSup_mono fun _ => le_sup_left
      · exact le_iSup_of_le 0 (by simp [e])
    · intro m n h
      have h0 : r ⊓ d i m ⊓ (r ⊓ d i n) = ⊥ := by
        rw [inf_inf_inf_comm,inf_idem,hu i _ _ h]
      apply disjoint_iff.mp
      unfold e
      apply disjoint_sup_left.mpr
      constructor
      · apply disjoint_sup_right.mpr
        refine ⟨disjoint_iff.mpr h0, ?_⟩
        split
        · exact disjoint_compl_right.mono_left inf_le_left
        · exact disjoint_bot_right
      · split
        · rename_i hm
          rw [ite_eq_right (show n ≠ 0 by rw [← hm]; exact h.symm),sup_bot_eq]
          exact disjoint_compl_left.mono_right inf_le_left
        · exact disjoint_bot_left
  refine ⟨⟨e,hp⟩, fun i k => ?_⟩
  change _ = r ⊓ e i k
  by_cases h : k = 0 <;> simp [e,h,inf_sup_left]

/-- The Boolean membership test for an arbitrary graph, on any region. -/
theorem graph_mem_of_function {x : BVSet.{0,0} C} {r : C}
    (hs : r ≤ subsetValue x (allPairs C))
    (ht : ∀ i, r ≤ ⨆ k, graphDigit x i k)
    (hu : ∀ i m n, m ≠ n → r ⊓ (graphDigit x i m ⊓ graphDigit x i n) = ⊥) :
    r ≤ (x ∈ᴮ graphSpace C) := by
  obtain ⟨d,hd⟩ := extend_digits (graphDigit x) ht hu
  have hn : normalizeSubset (allPairs C) x = graph (graphDigit x) := by
    simp only [normalizeSubset, separate, allPairs, graph, mk_index, mk_child, mk_weight,
      top_inf_eq, graphDigit, natPair]
    rfl
  have he := hs.trans (subsetValue_le_bvEq_normalizeSubset x _)
  rw [hn] at he
  have heq : r ≤ (graph (graphDigit x) =ᴮ graph d.val) := by
    rw [bvEq_eq_iInf_mem_iff]
    apply le_iInf
    intro z
    have h : r ⊓ (z ∈ᴮ graph (graphDigit x)) = r ⊓ (z ∈ᴮ graph d.val) := by
      simp only [graph, mem_mk, inf_iSup_eq, ← inf_assoc, hd]
    exact le_inf (le_himp_iff.mpr (h.le.trans inf_le_right))
      (le_himp_iff.mpr (h.ge.trans inf_le_right))
  rw [graphSpace,mem_mk]
  exact le_iSup_of_le d (le_inf le_top ((le_inf he heq).trans (bvEq_trans _ _ _)))

end Michael.First
