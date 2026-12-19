module

public import Michael.Combinatorics.LaverImage

/-!
# All members of the Boolean image

A membership region may be covered by many smaller equality regions.
No element of the index set is selected from an accepted infinite join.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.Forcing

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry} {C : Type} [CompleteBooleanAlgebra C]
  (j : CompleteLatticeHom (Completion (Laver U)) C)

noncomputable def graphGap (y : BVSet.{0,0} C) (a q : B) : C :=
  ⨅ N : ℕ, ⨆ n : ℕ, ⨆ _ : N ≤ n, ⨅ k : ℕ, ⨅ _ : n ≤ k, ⨅ _ : k ≤ q n, graphLe y k (a k)

noncomputable def graphSlow (y : BVSet.{0,0} C) : C :=
  ⨆ a : MonPlus, ⨅ q : BPlus, graphGap y a.val q.val

theorem graphSlow_branch (p : Choice j) (hU : HasProperties U) (hl : RelativeLaver j) :
    graphSlow (branchName j p) = ⊤ := by
  simp only [graphSlow, graphGap, graphLe_branch]
  exact p.slow hU hl

variable {j} {x y : BVSet.{0,0} C} {r : C}

theorem on_iSup {ι : Sort*} {f g : ι → C} (h : ∀ i, r ⊓ f i ≤ g i) :
    r ⊓ (⨆ i, f i) ≤ ⨆ i, g i := by
  rw [inf_iSup_eq]
  exact iSup_mono h

theorem on_iInf {ι : Sort*} {f g : ι → C} (h : ∀ i, r ⊓ f i ≤ g i) :
    r ⊓ (⨅ i, f i) ≤ ⨅ i, g i :=
  le_iInf fun i => (inf_le_inf le_rfl (iInf_le f i)).trans (h i)

theorem graphLe_congr (x y : BVSet.{0,0} C) (k m : ℕ) :
    (x =ᴮ y) ⊓ graphLe x k m ≤ graphLe y k m :=
  on_iSup fun _ => on_iSup fun _ => mem_congr_right _ _ _

theorem graphSlow_congr (x y : BVSet.{0,0} C) :
    (x =ᴮ y) ⊓ graphSlow x ≤ graphSlow y :=
  on_iSup fun _ => on_iInf fun _ => on_iInf fun _ => on_iSup fun _ => on_iSup fun _ =>
    on_iInf fun _ => on_iInf fun _ => on_iInf fun _ => graphLe_congr _ _ _ _

theorem compactName_induct {v : C}
    (h : ∀ p : Choice j, (branchName j p =ᴮ y) ≤ v) : (y ∈ᴮ compactName j) ≤ v := by
  rw [compactName, mem_mk]
  apply iSup_le
  intro p
  rw [top_inf_eq, bvEq_symm]
  exact h p

variable (j) (y)

theorem compactName_slow (hU : HasProperties U) (hl : RelativeLaver j) :
    (y ∈ᴮ compactName j) ≤ graphSlow y := by
  apply compactName_induct
  intro p
  have h := graphSlow_congr (branchName j p) y
  rwa [graphSlow_branch j p hU hl, inf_top_eq] at h

theorem compactName_natural (k : ℕ) : (y ∈ᴮ compactName j) ≤ ⨆ n, graphDigit y k n := by
  apply compactName_induct
  intro p
  have h : (branchName j p =ᴮ y) ⊓ (⨆ n, graphDigit (branchName j p) k n) ≤
      ⨆ n, graphDigit y k n := on_iSup fun _ => mem_congr_right _ _ _
  simp only [graphDigit_branch, digit_cover j _ p.chooses, inf_top_eq] at h
  exact h

theorem compactName_unique (k m n : ℕ) (hne : m ≠ n) :
    (y ∈ᴮ compactName j) ⊓ (graphDigit y k m ⊓ graphDigit y k n) = ⊥ := by
  apply bot_unique
  apply le_himp_iff.mp
  apply compactName_induct
  intro p
  rw [bvEq_symm]
  apply le_himp_iff.mpr
  calc
    _ ≤ graphDigit (branchName j p) k m ⊓ graphDigit (branchName j p) k n :=
      le_inf ((inf_le_inf le_rfl inf_le_left).trans (mem_congr_right _ _ _))
        ((inf_le_inf le_rfl inf_le_right).trans (mem_congr_right _ _ _))
    _ = ⊥ := by rw [graphDigit_branch, graphDigit_branch, digit_disjoint _ _ _ _ _ hne]

theorem compactName_mono {k l : ℕ} (hkl : k ≤ l) (m : ℕ) :
    (y ∈ᴮ compactName j) ⊓ graphLe y l m ≤ graphLe y k m := by
  apply le_himp_iff.mp
  apply compactName_induct
  intro p
  apply le_himp_iff.mpr
  apply le_trans _ (graphLe_congr (branchName j p) y k m)
  apply le_inf inf_le_left
  rw [bvEq_symm]
  apply (graphLe_congr y (branchName j p) l m).trans
  rw [graphLe_branch, graphLe_branch]
  exact outputLe_antitone j _ m hkl

end Michael.Ultra.Laver
