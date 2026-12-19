module

public import Michael.Combinatorics.LaverTransfer

/-!
# Old-function domination in the Boolean compactum

For any fixed old function choose one word in each possible row, before
the generic rows are known. The corresponding output is defined by the
running maximum. The cutoff for domination is itself read from a finite
generic prefix.
-/

@[expose] public section

open Set Michael.Forcing

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry} {C : Type*} [CompleteBooleanAlgebra C]

theorem hit_incompatible {s t : Node} (hlen : s.length ≤ t.length) (hne : ¬ s <:+ t) :
    hit (U := U) s ⊓ hit t = ⊥ := by
  apply bot_unique
  apply le_himp_iff.mp
  apply iSup_le
  intro P
  apply force_hit
  intro Q hQ ht
  exact (hne (List.suffix_of_suffix_length_le (P.property.trans (stem_suffix hQ)) ht hlen)).elim

theorem previous_max {s : Node} (h : s.Pairwise (fun x y => y.m < x.m)) :
    ∀ e ∈ s, e.m ≤ previous s := by
  intro e he
  cases s with
  | nil => simp at he
  | cons x t =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact le_rfl
    · exact ((List.pairwise_cons.mp h).1 e hmem).le

theorem find_edge {s : Node} {k : ℕ} (h : k < previous s) :
    ∃ (r : Node) (e : Entry), e :: r <:+ s ∧ previous r ≤ k ∧ k < e.m := by
  induction s with
  | nil => exact (Nat.not_lt_zero _ h).elim
  | cons x s ih =>
    by_cases hs : k < previous s
    · obtain ⟨r, e, hr, hle⟩ := ih hs
      exact ⟨r, e, hr.trans (List.suffix_cons _ _), hle⟩
    · exact ⟨s, x, List.suffix_refl _, le_of_not_gt hs, h⟩

variable (j : CompleteLatticeHom (Completion (Laver U)) C)

/-- Every selected sequence has a finite output bound at every coordinate. -/
theorem output_total (w : Words C) {region : C} (hw : Chooses j w region) (k : ℕ) :
    region ≤ ⨆ m, outputLe j w k m := by
  apply by_level j (k + 1)
  intro s hs
  by_cases hvalid : s.Pairwise (fun x y => y.m < x.m)
  · have hk : k < previous s := hs.symm.le.trans (length_le_previous hvalid)
    obtain ⟨r, e, hr, hle, hlt⟩ := find_edge hk
    have hhit := OrderHomClass.mono j (hit_mono hr)
    have hword := (inf_le_inf le_rfl hhit).trans (hw r e)
    calc
      region ⊓ j (hit s) = (region ⊓ j (hit s)) ⊓ ⨆ t, w r e t :=
        (inf_eq_left.mpr hword).symm
      _ ≤ _ := by
        rw [inf_iSup_eq]
        apply iSup_le
        intro t
        let m := max (earlierMax r) (t.val ⟨k, hlt⟩)
        apply le_iSup_of_le m
        apply le_iSup_of_le r
        apply le_iSup_of_le e
        apply le_iSup_of_le hle
        apply le_iSup_of_le hlt
        apply le_iSup_of_le t
        apply le_iSup_of_le (le_max_right _ _)
        have hp : region ⊓ j (hit s) ≤ pastLe w m r :=
          (inf_le_inf le_rfl (hhit.trans (OrderHomClass.mono j
            (hit_mono (List.suffix_cons _ _))))).trans
              (pastLe_of_earlierMax j w region hw (le_max_left _ _))
        exact inf_le_inf (le_inf (inf_le_right.trans hhit) hp) le_rfl
  · rw [hit_of_invalid hvalid, map_bot, inf_bot_eq]
    exact bot_le

/-- The Boolean value of a lower bound, written using the upper cut. -/
noncomputable def outputGe (w : Words C) (k n : ℕ) : C :=
  ⨅ m : ℕ, ⨅ _ : m < n, (outputLe j w k m)ᶜ

noncomputable def dominatedValue (w : Words C) (g : B) : C :=
  ⨆ N : ℕ, ⨅ k : ℕ, ⨅ _ : N ≤ k, outputGe j w k (g k)

/-- A deterministic selection of one word at each possible row. -/
noncomputable def fixedWords (C : Type*) [CompleteBooleanAlgebra C]
    (f : ∀ e : Entry, ↥e.L) : Words C :=
  fun _ e t => ⨆ _ : f e = t, ⊤

theorem fixed_chooses (f : ∀ e : Entry, ↥e.L) :
    Chooses j (fixedWords C f) ⊤ :=
  fun _ e => le_iSup_of_le (f e) (le_iSup_of_le rfl le_top)

theorem dominates_selection (hU : HasProperties U) (g : B)
    (f : ∀ e : Entry, ↥e.L)
    (hf : ∀ e, Dominates g e → ∀ k : Fin e.m, g k.val ≤ (f e).val k) :
    dominatedValue j (fixedWords C f) g = ⊤ := by
  apply top_unique
  have h : j (eventualRows (fun _ e => ⨆ _ : Dominates g e, ⊤)) = ⊤ := by
    rw [eventual_domination hU, map_top]
  apply h.ge.trans
  unfold eventualRows
  rw [map_iSup]
  apply iSup_le
  intro N
  let A : Completion (Laver U) :=
    ⨅ t : Node, ⨅ _ : N ≤ t.length, ⨅ e : Entry,
      hit (e :: t) ⇨ ⨆ _ : Dominates g e, ⊤
  apply by_level j N
  intro s hs
  by_cases valid : s.Pairwise (fun x y => y.m < x.m)
  · apply le_iSup_of_le (previous s)
    refine le_iInf fun k => le_iInf fun hk => le_iInf fun m => le_iInf fun hm => ?_
    apply le_compl_iff_disjoint_right.mpr
    unfold outputLe
    refine disjoint_iSup_iff.mpr fun t => disjoint_iSup_iff.mpr fun e =>
      disjoint_iSup_iff.mpr fun _ => disjoint_iSup_iff.mpr fun hlt =>
      disjoint_iSup_iff.mpr fun u => disjoint_iSup_iff.mpr fun hu => ?_
    by_cases heq : f e = u
    · subst u
      have hdis : Disjoint (j A ⊓ j (hit s)) (j (hit (e :: t))) := by
        by_cases hn : N ≤ t.length
        · have hb : ¬ Dominates g e := fun hge =>
            hm.not_ge ((hf e hge ⟨k, hlt⟩).trans hu)
          have htest : A ≤ hit (e :: t) ⇨ ⨆ _ : Dominates g e, ⊤ :=
            iInf_le_of_le t (iInf_le_of_le hn (iInf_le _ e))
          have hzero : A ⊓ hit (e :: t) = ⊥ := by
            apply bot_unique
            exact (le_himp_iff.mp htest).trans (iSup_le fun hge => (hb hge).elim)
          apply Disjoint.mono_left inf_le_left
          rw [disjoint_iff, ← map_inf, hzero, map_bot]
        · have hlen : (e :: t).length ≤ s.length := by rw [hs, List.length_cons]; omega
          have hincomp : ¬ e :: t <:+ s := fun hpre =>
            hlt.not_ge ((previous_max valid e (hpre.subset List.mem_cons_self)).trans hk)
          apply Disjoint.mono_left inf_le_right
          rw [disjoint_iff, ← map_inf, inf_comm, hit_incompatible hlen hincomp, map_bot]
      exact hdis.mono_right (inf_le_left.trans inf_le_left)
    · have hzero : fixedWords C f t e u = ⊥ := bot_unique (iSup_le fun he => (heq he).elim)
      rw [hzero, inf_bot_eq]
      exact disjoint_bot_right
  · rw [hit_of_invalid valid, map_bot, inf_bot_eq]
    exact bot_le

/-- The output selected using an old function eventually dominates that
function, and this remains true after the complete homomorphism. -/
theorem dominates_old (hU : HasProperties U) (g : B) :
    ∃ f : ∀ e : Entry, ↥e.L, Chooses j (fixedWords C f) ⊤ ∧
      dominatedValue j (fixedWords C f) g = ⊤ := by
  classical
  have choice (e : Entry) :
      ∃ t : ↥e.L, Dominates g e → ∀ k : Fin e.m, g k.val ≤ t.val k := by
    by_cases he : Dominates g e
    · obtain ⟨t, ht, hg⟩ := he
      exact ⟨⟨t, ht⟩, fun _ => hg⟩
    · obtain ⟨t, ht⟩ := e.ne
      exact ⟨⟨t, ht⟩, fun h => (he h).elim⟩
  choose f hf using choice
  exact ⟨f, fixed_chooses j f, dominates_selection j hU g f hf⟩

end Michael.Ultra.Laver
