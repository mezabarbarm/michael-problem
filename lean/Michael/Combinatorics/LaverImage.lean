module

public import Michael.Combinatorics.LaverRelative
public import Michael.Forcing.Pairs

/-!
# Graphs and the Boolean image of the product of the generic rows

The index set for the image in the later algebra includes all later
choices. Old functions are dominated by outputs of deterministic rules
for selecting one word in each possible row.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet
open Michael.Forcing

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry} {C : Type} [CompleteBooleanAlgebra C]
  (j : CompleteLatticeHom (Completion (Laver U)) C)

abbrev Rule := ℕ → ∀ e : Entry, ↥e.L

noncomputable def ruleValue (f : Rule) (i : ℕ) (x : Tagged) : C := by
  classical
  exact if f i x.1 = x.2 then j (rowValue i x.1) else ⊥

theorem ruleValue_sel (f : Rule) (i : ℕ) (e : Entry) :
    ruleValue j f i ⟨e, f i e⟩ = j (rowValue i e) := by
  simp [ruleValue]

noncomputable def Choice.ofRule (f : Rule) : Choice j where
  y := ruleValue j f
  partition i := by
    classical
    constructor
    · apply top_unique
      calc
        ⊤ = j (⨆ e, rowValue i e) := by rw [rowValue_cover, map_top]
        _ ≤ _ := by
          rw [map_iSup]
          exact iSup_le fun e => le_iSup_of_le ⟨e, f i e⟩ (ruleValue_sel j f i e).ge
    · rintro ⟨e, t⟩ ⟨d, u⟩ hne
      by_cases ht : f i e = t
      · subst t
        by_cases hu : f i d = u
        · subst u
          have hne' : e ≠ d := fun h => by subst d; exact hne rfl
          rw [ruleValue_sel, ruleValue_sel, ← map_inf, rowValue_disjoint _ _ _ hne', map_bot]
        · simp [ruleValue, hu]
      · simp [ruleValue, ht]
  belongs i x := by
    unfold ruleValue alphabet
    split
    · exact le_rfl
    · exact bot_le

noncomputable def defaultRule : Rule := fun _ e => ⟨e.ne.choose, e.ne.choose_spec⟩

theorem pastLe_mono_words {w v : Words C} (hw : ∀ s e t, w s e t ≤ v s e t)
    (m : ℕ) (s : Node) : pastLe w m s ≤ pastLe v m s := by
  induction s with
  | nil => exact le_rfl
  | cons e s ih =>
    exact inf_le_inf ih (iSup_mono fun t => iSup_mono fun _ => hw s e t)

theorem outputLe_mono_words {w v : Words C} (hw : ∀ s e t, w s e t ≤ v s e t)
    (k m : ℕ) : outputLe j w k m ≤ outputLe j v k m :=
  iSup_mono fun s => iSup_mono fun e => iSup_mono fun _ => iSup_mono fun _ =>
    iSup_mono fun t => iSup_mono fun _ =>
      inf_le_inf (inf_le_inf le_rfl (pastLe_mono_words hw m s)) (hw s e t)

theorem Choice.dominates (hU : HasProperties U) (g : B) :
    ∃ p : Choice j, dominatedValue j (Choice.words j p) g = ⊤ := by
  obtain ⟨f, _, hf⟩ := dominates_old j hU g
  let p := Choice.ofRule j (fun _ => f)
  have hle (s : Node) (e : Entry) (t : ↥e.L) :
      Choice.words j p s e t ≤ fixedWords C f s e t := by
    by_cases h : f e = t
    · exact le_iSup_of_le h le_top
    · simp [Choice.words, p, ofRule, ruleValue, h]
  refine ⟨p, top_unique (hf.ge.trans ?_)⟩
  exact iSup_mono fun _ => iInf_mono fun k => iInf_mono fun _ =>
    iInf_mono fun m => iInf_mono fun _ => compl_le_compl (outputLe_mono_words j hle k m)

/-- The graph of the running maximum for this choice. -/
noncomputable def branchName (p : Choice j) : BVSet.{0,0} C :=
  BVSet.mk ℕ (fun k => ordered (check (k : Ordinal.{0}).toPSet)
    (outputName j (Choice.words j p) k)) (fun _ => ⊤)

/-- Image of all choices in the later algebra. -/
noncomputable def compactName : BVSet.{0,0} C :=
  BVSet.mk (Choice j) (branchName j) (fun _ => ⊤)

theorem branch_mem (p : Choice j) : (branchName j p ∈ᴮ compactName j) = ⊤ := by
  rw [compactName, mem_mk]
  apply top_unique
  apply le_iSup_of_le p
  simp only [bvEq_refl, inf_top_eq, le_refl]

theorem compactName_nonempty : ∃ y, (y ∈ᴮ compactName j) = ⊤ :=
  ⟨_, branch_mem j (Choice.ofRule j defaultRule)⟩

noncomputable def graphDigit (y : BVSet.{0,0} C) (k n : ℕ) : C :=
  ordered (check (k : Ordinal.{0}).toPSet) (check (n : Ordinal.{0}).toPSet) ∈ᴮ y

noncomputable def graphLe (y : BVSet.{0,0} C) (k m : ℕ) : C := ⨆ n ≤ m, graphDigit y k n

theorem graphDigit_branch (p : Choice j) (k n : ℕ) :
    graphDigit (branchName j p) k n = digit j (Choice.words j p) k n := by
  rw [graphDigit, branchName, mem_mk, ← outputName_eq j _ p.chooses]
  simp only [top_inf_eq, bvEq_ordered]
  apply le_antisymm
  · apply iSup_le
    intro m
    by_cases h : k = m
    · subst m
      rw [bvEq_symm (check (n : Ordinal.{0}).toPSet)]
      exact inf_le_right
    · have hb : (check (𝔹 := C) (k : Ordinal.{0}).toPSet =ᴮ
          check (m : Ordinal.{0}).toPSet) = ⊥ :=
        check_bvEq_bot_of_not_equiv fun eq =>
          h (Nat.cast_injective (R := Ordinal.{0}) (Ordinal.toZFSet_injective (ZFSet.eq.mpr eq)))
      rw [hb, bot_inf_eq]
      exact bot_le
  · apply le_iSup_of_le k
    rw [bvEq_refl, top_inf_eq, bvEq_symm]

theorem graphLe_branch (p : Choice j) (k m : ℕ) :
    graphLe (branchName j p) k m = outputLe j (Choice.words j p) k m := by
  simp only [graphLe, graphDigit_branch, digit_cut]

noncomputable def graphDominates (y : BVSet.{0,0} C) (g : B) : C :=
  ⨆ N : ℕ, ⨅ k : ℕ, ⨅ _ : N ≤ k, ⨅ m : ℕ, ⨅ _ : m < g k, (graphLe y k m)ᶜ

theorem compactName_dominates (hU : HasProperties U) (g : B) :
    ∃ y, (y ∈ᴮ compactName j) = ⊤ ∧ graphDominates y g = ⊤ := by
  obtain ⟨p, hp⟩ := Choice.dominates j hU g
  exact ⟨_, branch_mem j p, by simpa only [graphDominates, graphLe_branch] using
    (show (⨆ N : ℕ, ⨅ k : ℕ, ⨅ _ : N ≤ k, ⨅ m : ℕ, ⨅ _ : m < g k,
      (outputLe j (Choice.words j p) k m)ᶜ) = ⊤ from hp)⟩

end Michael.Ultra.Laver
