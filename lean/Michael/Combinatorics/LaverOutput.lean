module

public import Michael.Combinatorics.LaverDomination

/-!
# Actual names for the digits of a selected branch

The upper cuts defining the output are increasing in the bound and
decreasing in the coordinate. Disjointifying the first variable and
mixing the finite ordinal names realizes these cuts by natural numbers.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet
open Michael.Forcing

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry} {C : Type*} [CompleteBooleanAlgebra C]
variable (j : CompleteLatticeHom (Completion (Laver U)) C) (w : Words C)

theorem pastLe_mono {m n : ℕ} (hm : m ≤ n) (s : Node) : pastLe w m s ≤ pastLe w n s := by
  induction s with
  | nil => exact le_rfl
  | cons e s ih =>
    apply inf_le_inf ih
    exact iSup_le fun t => iSup_le fun h => le_iSup_of_le t
      (le_iSup_of_le (fun l => (h l).trans hm) le_rfl)

theorem outputLe_mono (k : ℕ) : Monotone (outputLe j w k) := by
  intro m n h
  unfold outputLe
  refine iSup_le fun s => iSup_le fun e => iSup_le fun hs => iSup_le fun he =>
    iSup_le fun t => iSup_le fun ht => ?_
  exact le_iSup_of_le s (le_iSup_of_le e (le_iSup_of_le hs (le_iSup_of_le he
    (le_iSup_of_le t (le_iSup_of_le (ht.trans h)
      (inf_le_inf (inf_le_inf le_rfl (pastLe_mono w h s)) le_rfl))))))

theorem outputLe_of_past {k m : ℕ} {s : Node} (h : k < previous s) :
    j (hit s) ⊓ pastLe w m s ≤ outputLe j w k m := by
  induction s with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons e s ih =>
    by_cases hk : k < previous s
    · exact (inf_le_inf (OrderHomClass.mono j (hit_mono (List.suffix_cons _ _)))
        inf_le_left).trans (ih hk)
    · rw [pastLe, ← inf_assoc, inf_iSup_eq]
      apply iSup_le
      intro t
      rw [inf_iSup_eq]
      apply iSup_le
      intro ht
      exact le_iSup_of_le s (le_iSup_of_le e (le_iSup_of_le (le_of_not_gt hk)
        (le_iSup_of_le h (le_iSup_of_le t (le_iSup_of_le (ht _) le_rfl)))))

theorem outputLe_antitone (m : ℕ) : Antitone (fun k => outputLe j w k m) := by
  intro k l hkl
  unfold outputLe
  refine iSup_le fun s => iSup_le fun e => iSup_le fun hs => iSup_le fun he =>
    iSup_le fun t => iSup_le fun ht => ?_
  by_cases h : previous s ≤ k
  · have hk := lt_of_le_of_lt hkl he
    have hle : t.val ⟨k, hk⟩ ≤ m :=
      (e.mono _ t.property (show (⟨k, hk⟩ : Fin e.m) ≤ ⟨l, he⟩ from hkl)).trans ht
    exact le_iSup_of_le s (le_iSup_of_le e (le_iSup_of_le h (le_iSup_of_le hk
      (le_iSup_of_le t (le_iSup_of_le hle le_rfl)))))
  · exact (inf_le_left.trans (inf_le_inf
      (OrderHomClass.mono j (hit_mono (List.suffix_cons _ _))) le_rfl)).trans
        (outputLe_of_past j w (lt_of_not_ge h))

/-- Boolean value of equality to an exact digit. -/
noncomputable def digit (k : ℕ) : ℕ → C := disjointed (outputLe j w k)

theorem digit_cover (hw : Chooses j w ⊤) (k : ℕ) : (⨆ n, digit j w k n) = ⊤ := by
  unfold digit
  rw [iSup_disjointed]
  exact top_unique (output_total j w hw k)

theorem digit_cut (k m : ℕ) :
    (⨆ n ≤ m, digit j w k n) = outputLe j w k m := by
  rw [← partialSups_eq_biSup, digit, partialSups_disjointed]
  exact congrFun (outputLe_mono j w k).partialSups_eq m

theorem digit_disjoint (k n m : ℕ) (hne : n ≠ m) :
    digit j w k n ⊓ digit j w k m = ⊥ :=
  disjoint_iff.mp (disjoint_disjointed _ hne)

/-- The name for each digit uses checked von Neumann naturals. -/
noncomputable def outputName (k : ℕ) : BVSet.{0,_} C :=
  mixture (digit j w k) (fun n => check (n : Ordinal.{0}).toPSet)

theorem digit_le_outputName (k n : ℕ) :
    digit j w k n ≤ (outputName j w k =ᴮ check (n : Ordinal.{0}).toPSet) :=
  coefficient_le_bvEq_mixture _ _
    (coefficients_compatible_of_pairwise_disjoint _ _ (digit_disjoint j w k)) n

theorem outputName_eq (hw : Chooses j w ⊤) (k n : ℕ) :
    (outputName j w k =ᴮ check (n : Ordinal.{0}).toPSet) = digit j w k n := by
  refine le_antisymm ?_ (digit_le_outputName j w k n)
  let x := outputName j w k
  let c (n : ℕ) := check (𝔹 := C) (n : Ordinal.{0}).toPSet
  have he : (x =ᴮ c n) = (x =ᴮ c n) ⊓ ⨆ m, digit j w k m := by
    rw [digit_cover j w hw, inf_top_eq]
  rw [show (outputName j w k =ᴮ check (n : Ordinal.{0}).toPSet) = _ from he, inf_iSup_eq]
  apply iSup_le
  intro m
  by_cases h : n = m
  · subst m
    exact inf_le_right
  · have hb : (c n =ᴮ c m) = ⊥ :=
      check_bvEq_bot_of_not_equiv fun eq =>
        h (Nat.cast_injective (R := Ordinal.{0}) (Ordinal.toZFSet_injective (ZFSet.eq.mpr eq)))
    have hle : (x =ᴮ c n) ⊓ digit j w k m ≤ (c n =ᴮ c m) := by
      rw [bvEq_symm x (c n)]
      exact (inf_le_inf le_rfl (digit_le_outputName j w k m)).trans (bvEq_trans _ x _)
    exact (hle.trans_eq hb).trans bot_le

theorem outputName_cut (hw : Chooses j w ⊤) (k m : ℕ) :
    (⨆ n ≤ m, (outputName j w k =ᴮ check (n : Ordinal.{0}).toPSet)) =
      outputLe j w k m := by
  simp only [outputName_eq j w hw]
  exact digit_cut j w k m

theorem outputName_natural (hw : Chooses j w ⊤) (k : ℕ) :
    (⨆ n : ℕ, (outputName j w k =ᴮ check (n : Ordinal.{0}).toPSet)) = ⊤ := by
  simp only [outputName_eq j w hw]
  exact digit_cover j w hw k

/-- Nondecreasing output, directly in terms of the names. -/
theorem outputName_mono (hw : Chooses j w ⊤) {k l : ℕ} (h : k ≤ l) (m : ℕ) :
    (⨆ n ≤ m, (outputName j w l =ᴮ check (n : Ordinal.{0}).toPSet)) ≤
      (⨆ n ≤ m, (outputName j w k =ᴮ check (n : Ordinal.{0}).toPSet)) := by
  rw [outputName_cut j w hw, outputName_cut j w hw]
  exact outputLe_antitone j w m h

end Michael.Ultra.Laver
