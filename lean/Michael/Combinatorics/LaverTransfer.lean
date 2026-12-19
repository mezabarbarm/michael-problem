module

public import Michael.Combinatorics.LaverCompact
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Transporting the row tests through a complete homomorphism

The chosen words have values in the later Boolean algebra. The lists
catching them have values in the earlier Boolean completion. The proof
does not require the words to come from the earlier algebra.
-/

@[expose] public section

open Set
open Michael.Forcing

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry} {C : Type*} [CompleteBooleanAlgebra C]

/-- A later Boolean reading of the chosen word at each possible edge. -/
abbrev Words (C : Type*) := ∀ (_s : Node) (e : Entry), ↥e.L → C

/-- Every earlier row is bounded by m. For a nondecreasing word its
maximum occurs on the last digit, which is retained in its own interval. -/
noncomputable def pastLe (w : Words C) (m : ℕ) : Node → C
  | [] => ⊤
  | e :: s => pastLe w m s ⊓
      ⨆ t : ↥e.L, ⨆ _ : ∀ l, t.val l ≤ m, w s e t

/-- Boolean comparison of the running maximum with m, computed from the
finite output prefix through k. -/
noncomputable def outputLe (j : CompleteLatticeHom (Completion (Laver U)) C)
    (w : Words C) (k m : ℕ) : C :=
  ⨆ s : Node, ⨆ e : Entry, ⨆ _ : previous s ≤ k, ⨆ hk : k < e.m,
    ⨆ t : ↥e.L, ⨆ _ : t.val ⟨k, hk⟩ ≤ m,
      j (hit (e :: s)) ⊓ pastLe w m s ⊓ w s e t

noncomputable def windowValue (j : CompleteLatticeHom (Completion (Laver U)) C)
    (w : Words C) (a q : B) (N : ℕ) : C :=
  ⨆ n : ℕ, ⨆ _ : N ≤ n, ⨅ k : ℕ, ⨅ _ : n ≤ k, ⨅ _ : k ≤ q n, outputLe j w k (a k)

/-- The Boolean interval predicate with the same quantifier order as G. -/
noncomputable def gapValue (j : CompleteLatticeHom (Completion (Laver U)) C)
    (w : Words C) (a q : B) : C := ⨅ N : ℕ, windowValue j w a q N

variable (j : CompleteLatticeHom (Completion (Laver U)) C)
  (w : Words C) (z : RowLabels U) (region : C)

/-- On the specified region a word is chosen whenever the edge occurs.
Only totality is needed for the upper bounds. -/
def Chooses : Prop :=
  ∀ s e, region ⊓ j (hit (e :: s)) ≤ ⨆ t, w s e t

/-- Transported lists catch the later reading on the specified region. -/
def Captures : Prop :=
  ∀ s e (u : Small s e), region ⊓ j (hit (e :: s) ⊓ z s e u) ≤
    ⨆ t : {t : ↥e.L // t.val ∈ u.val}, w s e t.val

theorem pastLe_of_earlierMax (hw : Chooses j w region) {s : Node} {m : ℕ}
    (hm : earlierMax s ≤ m) : region ⊓ j (hit s) ≤ pastLe w m s := by
  induction s with
  | nil => exact le_top
  | cons e s ih =>
    obtain ⟨hrow, hprev⟩ := max_le_iff.mp hm
    apply le_inf
    · exact (inf_le_inf le_rfl (OrderHomClass.mono j (hit_mono (List.suffix_cons _ _)))).trans (ih hprev)
    · apply (hw s e).trans
      apply iSup_le
      intro t
      have hle (l : Fin e.m) : t.val l ≤ m := by
        apply le_trans _ hrow
        exact Finset.le_sup_of_le t.property (Finset.le_sup (f := t.val) (Finset.mem_univ _))
      exact le_iSup_of_le t (le_iSup_of_le hle le_rfl)

theorem length_le_previous {s : Node} (h : s.Pairwise (fun x y => y.m < x.m)) :
    s.length ≤ previous s := by
  induction s with
  | nil => exact le_rfl
  | cons e s ih =>
    obtain ⟨hg, hs⟩ := List.pairwise_cons.mp h
    have he : previous s < e.m := by
      cases s with
      | nil => exact e.pos
      | cons x t => exact hg x List.mem_cons_self
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hs) he)

/-- The Boolean partition at one level can be used after transport,
without selecting any fixed row in a prime quotient. -/
theorem by_level (n : ℕ) {x y : C}
    (h : ∀ s : Node, s.length = n → x ⊓ j (hit s) ≤ y) : x ≤ y := by
  calc
    x = x ⊓ j (⨆ t : {t : Node // t.length = n}, hit t.val) := by
      rw [hit_level, map_top, inf_top_eq]
    _ ≤ y := by
      rw [map_iSup, inf_iSup_eq]
      exact iSup_le fun t => h t.val t.property

theorem window_of_row (hw : Chooses j w region) (hc : Captures j w z region)
    {s : Node} {e : Entry} {a q : B} {N : ℕ} (hN : N ≤ s.length) :
    region ⊓ j (hit (e :: s) ⊓ rowTest z a q s e) ≤ windowValue j w a q N := by
  by_cases hvalid : (e :: s).Pairwise (fun x y => y.m < x.m)
  · have hlen := length_le_previous (List.pairwise_cons.mp hvalid).2
    unfold rowTest
    rw [inf_iSup_eq, map_iSup, inf_iSup_eq]
    apply iSup_le
    intro u
    let X := region ⊓ j (hit (e :: s) ⊓ z s e u.val)
    have hx : X ≤ region ⊓ j (hit (e :: s)) := inf_le_inf le_rfl (OrderHomClass.mono j inf_le_left)
    calc
      X = X ⊓ ⨆ t : {t : ↥e.L // t.val ∈ u.val.val}, w s e t.val :=
        (inf_eq_left.mpr (hc s e u.val)).symm
      _ ≤ windowValue j w a q N := by
        rw [inf_iSup_eq]
        apply iSup_le
        intro t
        obtain ⟨n, hn, _, he, hrow⟩ := u.property t.val.val t.property
        apply le_iSup_of_le n
        apply le_iSup_of_le (hN.trans (hlen.trans hn))
        refine le_iInf fun k => le_iInf fun hk => le_iInf fun hq => ?_
        obtain ⟨hm, ht⟩ := max_le_iff.mp (hrow k hk hq)
        apply le_iSup_of_le s
        apply le_iSup_of_le e
        apply le_iSup_of_le (hn.trans hk)
        apply le_iSup_of_le (lt_of_le_of_lt hq he)
        apply le_iSup_of_le t.val
        apply le_iSup_of_le ht
        have hpre : X ≤ pastLe w (a k) s :=
          (hx.trans (inf_le_inf le_rfl (OrderHomClass.mono j (hit_mono (List.suffix_cons _ _))))).trans
            (pastLe_of_earlierMax j w region hw hm)
        exact inf_le_inf (le_inf (hx.trans inf_le_right) hpre) le_rfl
  · rw [hit_of_invalid hvalid, bot_inf_eq, map_bot, inf_bot_eq]
    exact bot_le

theorem gap_of_eventualRows (hw : Chooses j w region) (hc : Captures j w z region)
    (a q : B) :
    region ⊓ j (eventualRows (rowTest z a q)) ≤ gapValue j w a q := by
  unfold eventualRows
  rw [map_iSup, inf_iSup_eq]
  apply iSup_le
  intro L
  apply le_iInf
  intro N
  apply by_level j (max L N + 1)
  intro t hlen
  cases t with
  | nil => simp at hlen
  | cons e s =>
    have hs : s.length = max L N := Nat.succ.inj hlen
    have hl : L ≤ s.length := (le_max_left _ _).trans_eq hs.symm
    have hn : N ≤ s.length := (le_max_right _ _).trans_eq hs.symm
    let A : Completion (Laver U) :=
      ⨅ r : Node, ⨅ _ : L ≤ r.length, ⨅ d : Entry, hit (d :: r) ⇨ rowTest z a q r d
    have hle : A ≤ hit (e :: s) ⇨ rowTest z a q s e :=
      iInf_le_of_le s (iInf_le_of_le hl (iInf_le _ e))
    have had : A ⊓ hit (e :: s) ≤ hit (e :: s) ⊓ rowTest z a q s e :=
      le_inf inf_le_right (le_himp_iff.mp hle)
    rw [inf_assoc, ← map_inf]
    exact (inf_le_inf le_rfl (OrderHomClass.mono j had)).trans (window_of_row j w z region hw hc hn)

/-- The slow-branch implication of Theorem 1.5(2). The branch reading may
belong to any later complete Boolean algebra. The old bound is chosen
before all old delays. The two hypotheses concern exactly the choice
and the capture of its words by the earlier list labels. -/
theorem slow_captured (hU : HasProperties U) (hw : Chooses j w region)
    (hc : Captures j w z region) :
    region ⊓ j (validRows z) ≤ ⨆ a : MonPlus, ⨅ q : BPlus, gapValue j w a.val q.val := by
  apply le_trans (inf_le_inf le_rfl (OrderHomClass.mono j (row_uniformity hU z)))
  rw [map_iSup, inf_iSup_eq]
  apply iSup_le
  intro a
  apply le_iSup_of_le a
  apply le_iInf
  intro q
  exact (inf_le_inf le_rfl (OrderHomClass.mono j (iInf_le _ q))).trans
    (gap_of_eventualRows j w z region hw hc a.val q.val)

end Michael.Ultra.Laver
