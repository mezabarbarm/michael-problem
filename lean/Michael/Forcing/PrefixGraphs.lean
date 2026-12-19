module

public import Michael.Forcing.PrefixValues

/-! The graph interpretation of finite agreement. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First Michael.Ultra.Cover

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem coordinateAgree_graph (u v : DigitName C) (i : ℕ) :
    coordinateAgree (graph u.val) (graph v.val) (check (i : Ordinal.{0}).toPSet) =
      same (u.val i) (v.val i) := by
  apply le_antisymm
  · let r := coordinateAgree (graph u.val) (graph v.val) (check (i : Ordinal.{0}).toPSet)
    change r ≤ _
    rw [← inf_top_eq r,← (u.property i).1,inf_iSup_eq]
    apply iSup_le
    intro k
    have h : r ≤ u.val i k ⇨ v.val i k := by
      have h := (iInf_le
        (fun z : BVSet.{0,0} C =>
          (graphValue (graph u.val) (check (i : Ordinal.{0}).toPSet) z ⇨
            graphValue (graph v.val) (check (i : Ordinal.{0}).toPSet) z) ⊓
          (graphValue (graph v.val) (check (i : Ordinal.{0}).toPSet) z ⇨
            graphValue (graph u.val) (check (i : Ordinal.{0}).toPSet) z))
        (check (k : Ordinal.{0}).toPSet)).trans inf_le_left
      change r ≤ Michael.Ultra.Laver.graphDigit (graph u.val) i k ⇨
        Michael.Ultra.Laver.graphDigit (graph v.val) i k at h
      simpa only [graph_digit] using h
    exact le_iSup_of_le k (le_inf inf_le_right
      ((inf_le_inf h le_rfl).trans himp_inf_le))
  · have transfer (u v : DigitName C) (z : BVSet.{0,0} C) :
        same (u.val i) (v.val i) ⊓ graphValue (graph u.val)
          (check (i : Ordinal.{0}).toPSet) z ≤
          graphValue (graph v.val) (check (i : Ordinal.{0}).toPSet) z := by
      rw [graphValue_at_nat,graphValue_at_nat,inf_iSup_eq]
      apply iSup_le
      intro k
      exact le_iSup_of_le k (le_inf
        ((inf_le_inf le_rfl inf_le_left).trans (same_le (u.property i) (v.val i) k))
        (inf_le_right.trans inf_le_right))
    apply le_iInf
    intro z
    apply le_inf (le_himp_iff.mpr (transfer u v z))
    apply le_himp_iff.mpr
    simpa only [same_comm (v.val i) (u.val i)] using transfer v u z

theorem prefixValue_graph (u v : DigitName C) (n : ℕ) :
    prefixValue (graph u.val) (graph v.val) (check (n : Ordinal.{0}).toPSet) =
      prefixAgree u v n := by
  simp only [prefixValue_checked,coordinateAgree_graph,prefixAgree]

theorem prefixValue_cylinder (u v : DigitName C) (n : ℕ) (s : CylinderWord) (hs : s.1 ≤ n) :
    prefixValue (graph u.val) (graph v.val) (check (n : Ordinal.{0}).toPSet) ⊓
      cylinder (graph u.val) s ≤ cylinder (graph v.val) s := by
  rw [prefixValue_graph]
  exact prefix_cylinder u v n s hs

end Michael.Forcing
