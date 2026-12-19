module

public import Michael.First.Graph
import all BooleanValuedAnalysis.SetTheory.ZF.Powerset
import all BooleanValuedAnalysis.SetTheory.ZF.Separation

/-! A total digit name agreeing with an arbitrary real name on its specified region. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First
open Michael.Ultra.Laver (graphDigit)

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem real_graph_on (x : BVSet.{0,0} C) (r : C) (hr : r ≤ (x ∈ᴮ graphSpace C)) :
    ∃ d : DigitName C,r ≤ (x =ᴮ graph d.val) := by
  obtain ⟨d,hd⟩ := extend_digits (graphDigit x)
    (fun i => hr.trans (graph_total x i))
    (fun i m n h => bot_unique ((inf_le_inf hr le_rfl).trans (graph_unique x i h).le))
  have hn : normalizeSubset (allPairs C) x = graph (graphDigit x) := by
    simp only [normalizeSubset,separate,allPairs,graph,mk_index,mk_child,mk_weight,
      top_inf_eq,graphDigit,natPair]
    rfl
  have he := (hr.trans (graph_subset x)).trans (subsetValue_le_bvEq_normalizeSubset x _)
  rw [hn] at he
  refine ⟨d,(le_inf he ?_).trans (bvEq_trans _ _ _)⟩
  rw [bvEq_eq_iInf_mem_iff]
  apply le_iInf
  intro z
  have h : r ⊓ (z ∈ᴮ graph (graphDigit x)) = r ⊓ (z ∈ᴮ graph d.val) := by
    simp only [graph,mem_mk,inf_iSup_eq,← inf_assoc,hd]
  exact le_inf (le_himp_iff.mpr (h.le.trans inf_le_right))
    (le_himp_iff.mpr (h.ge.trans inf_le_right))

theorem extensional_compl {φ : BVSet.{0,0} C → C} (hφ : Extensional φ) :
    Extensional (fun x => (φ x)ᶜ) := by
  intro x y
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  apply bot_unique
  have h := hφ y x
  rw [bvEq_symm y x] at h
  exact (le_inf
    ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans h)
    (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot

end Michael.Forcing
