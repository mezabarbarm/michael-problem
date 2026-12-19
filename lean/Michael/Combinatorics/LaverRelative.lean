module

public import Michael.Combinatorics.LaverOutput

/-!
# The relative Laver property and capture of choices

A Boolean partition is a name for an element of a fixed set. A family
of truth values indexed by that set is a name for a subset. We require
the latter to be locally contained in a finite set. This allows a
different finite alphabet on different Boolean regions.
-/

@[expose] public section

open Set
open Michael.Forcing

namespace Michael

variable {D C : Type*} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra C]
  {X : Type*}

/-- A name for an element of X presented by its Boolean equality values. -/
def Partition (v : X → C) : Prop :=
  (⨆ x, v x) = ⊤ ∧ ∀ x y, x ≠ y → v x ⊓ v y = ⊥

/-- A Boolean name for a finite subset of X. No fixed size bound is imposed. -/
def LocallyFiniteAlphabet (E : X → D) : Prop :=
  (⨆ x, E x) = ⊤ ∧ (⨆ F : Finset X, ⨅ x, ⨅ _ : x ∉ F, (E x)ᶜ) = ⊤

/-- The width i+1 form of the Laver property of the tail over the
earlier algebra. It quantifies over arbitrary countable ambient sets,
earlier finite alphabets and later choices. The witnessing slalom names
are earlier partitions, indexed by finite subsets of the ambient set.
Intersecting with the finite alphabet is optional. -/
def RelativeLaver (j : CompleteLatticeHom D C) : Prop :=
  ∀ (X : Type) [_inst : Countable X] (E : ℕ → X → D), (∀ i, LocallyFiniteAlphabet (E i)) →
    ∀ y : ℕ → X → C, (∀ i, Partition (y i)) → (∀ i x, y i x ≤ j (E i x)) →
    ∀ p : C, p ≠ ⊥ → ∃ r : C, r ≠ ⊥ ∧ r ≤ p ∧
      ∃ z : ℕ → Finset X → D, (∀ i, Partition (z i)) ∧
        (∀ i F, z i F ≠ ⊥ → F.card ≤ i + 1) ∧
        ∀ i F, r ⊓ j (z i F) ≤ ⨆ x : ↥F, y i x.val

namespace Ultra.Laver

variable {U : Ultrafilter Entry}

/-- A single countable set containing all possible selected words.
The tag identifies the row and can itself vary in the extension. -/
abbrev Tagged := Σ e : Entry, ↥e.L

noncomputable def alphabet (U : Ultrafilter Entry) (i : ℕ) (x : Tagged) :
    Completion (Laver U) := rowValue i x.1

theorem alphabet_finite (U : Ultrafilter Entry) (i : ℕ) :
    LocallyFiniteAlphabet (alphabet U i) := by
  classical
  constructor
  · apply top_unique
    rw [← rowValue_cover U i]
    apply iSup_le
    intro e
    obtain ⟨t, ht⟩ := e.ne
    exact le_iSup_of_le (⟨e, ⟨t, ht⟩⟩ : Tagged) le_rfl
  · apply top_unique
    rw [← rowValue_cover U i]
    apply iSup_le
    intro e
    let F := Finset.univ.image (fun t : ↥e.L => (⟨e, t⟩ : Tagged))
    apply le_iSup_of_le F
    refine le_iInf fun x => le_iInf fun hx => ?_
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    apply rowValue_disjoint
    rintro he
    obtain ⟨f, t⟩ := x
    change e = f at he
    subst f
    exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ t))

variable (j : CompleteLatticeHom (Completion (Laver U)) C)

/-- An arbitrary later choice through the finite generic rows. -/
structure Choice where
  y : ℕ → Tagged → C
  partition : ∀ i, Partition (y i)
  belongs : ∀ i x, y i x ≤ j (alphabet U i x)

def Choice.words (p : Choice j) : Words C :=
  fun s e t => p.y s.length ⟨e, t⟩

variable {j}

theorem Choice.wrong_tag (p : Choice j) (s : Node) (e : Entry) (x : Tagged)
    (he : e ≠ x.1) : j (hit (e :: s)) ⊓ p.y s.length x = ⊥ := by
  apply bot_unique
  apply (inf_le_inf (OrderHomClass.mono j (hit_le_rowValue s e))
    (p.belongs s.length x)).trans
  unfold alphabet
  rw [← map_inf, rowValue_disjoint _ _ _ he, map_bot]

theorem Choice.chooses (p : Choice j) : Chooses j (Choice.words j p) ⊤ := by
  intro s e
  rw [top_inf_eq]
  calc
    j (hit (e :: s)) = j (hit (e :: s)) ⊓ ⨆ x, p.y s.length x := by
      rw [(p.partition _).1, inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      apply iSup_le
      rintro ⟨f, t⟩
      by_cases he : e = f
      · subst f
        exact le_iSup_of_le t inf_le_right
      · rw [p.wrong_tag s e ⟨f, t⟩ he]
        exact bot_le

/-- Intersect a finite list of tagged words with a fixed row. -/
noncomputable def restrictList (e : Entry) (F : Finset Tagged) : Finset (DigitWord e.m) := by
  classical
  exact e.L.filter fun t => ∃ ht : t ∈ e.L, (⟨e, ⟨t, ht⟩⟩ : Tagged) ∈ F

theorem restrictList_subset (e : Entry) (F : Finset Tagged) : restrictList e F ⊆ e.L := by
  classical
  exact Finset.filter_subset _ _

theorem restrictList_mem (e : Entry) (F : Finset Tagged) (t : ↥e.L)
    (ht : (⟨e, t⟩ : Tagged) ∈ F) : t.val ∈ restrictList e F := by
  classical
  exact Finset.mem_filter.mpr ⟨t.property, t.property, ht⟩

theorem restrictList_card (e : Entry) (F : Finset Tagged) :
    (restrictList e F).card ≤ F.card := by
  classical
  let f : ↥(restrictList e F) → Tagged := fun t => ⟨e, ⟨t.val, restrictList_subset e F t.property⟩⟩
  have hf (t : ↥(restrictList e F)) : f t ∈ F := by
    obtain ⟨_, h⟩ := (Finset.mem_filter.mp t.property).2
    exact h
  let g : ↥(restrictList e F) → ↥F := fun t => ⟨f t, hf t⟩
  have inj : Function.Injective g := by
    intro t u h
    have he : f t = f u := congrArg Subtype.val h
    have he' := (Sigma.mk.inj he).2
    exact Subtype.ext (congrArg (fun a : ↥e.L => a.val) (eq_of_heq he'))
  simpa using Fintype.card_le_of_injective g inj

noncomputable def listsOf (z : ℕ → Finset Tagged → Completion (Laver U)) : RowLabels U :=
  fun s e u => ⨆ F, ⨆ _ : restrictList e F = u.val, z s.length F

theorem valid_listsOf (z : ℕ → Finset Tagged → Completion (Laver U))
    (hp : ∀ i, Partition (z i)) (hc : ∀ i F, z i F ≠ ⊥ → F.card ≤ i + 1) :
    validRows (listsOf z) = ⊤ := by
  apply top_unique
  refine le_iInf fun s => le_iInf fun e => le_himp_iff.mpr ?_
  apply le_trans (b := (⊤ : Completion (Laver U))) le_top
  rw [← (hp s.length).1]
  apply iSup_le
  intro F
  by_cases h : z s.length F = ⊥
  · rw [h]; exact bot_le
  · let u : Small s e := ⟨restrictList e F, restrictList_subset e F,
      (restrictList_card e F).trans (hc _ _ h)⟩
    exact le_iSup_of_le u (le_iSup_of_le F (le_iSup_of_le rfl le_rfl))

theorem Choice.captured (p : Choice j) (z : ℕ → Finset Tagged → Completion (Laver U))
    (r : C) (hz : ∀ i F, r ⊓ j (z i F) ≤ ⨆ x : ↥F, p.y i x.val) :
    Captures j (Choice.words j p) (listsOf z) r := by
  intro s e u
  unfold listsOf
  rw [inf_iSup_eq, map_iSup, inf_iSup_eq]
  apply iSup_le
  intro F
  rw [inf_iSup_eq, map_iSup, inf_iSup_eq]
  apply iSup_le
  intro he
  rw [map_inf, inf_left_comm]
  apply (inf_le_inf le_rfl (hz s.length F)).trans
  rw [inf_iSup_eq]
  apply iSup_le
  rintro ⟨⟨f, t⟩, ht⟩
  by_cases h : e = f
  · subst f
    have hmem : t.val ∈ u.val := he ▸ restrictList_mem e F t ht
    exact le_iSup_of_le (⟨t, hmem⟩ : {t : ↥e.L // t.val ∈ u.val}) inf_le_right
  · exact (p.wrong_tag s e ⟨f, t⟩ h).le.trans bot_le

/-- The relative Laver property supplies the capturing slalom. Hence
the slow-branch assertion holds on the full later Boolean region for
every later choice, without a separate capture hypothesis. -/
theorem Choice.slow (p : Choice j) (hU : HasProperties U) (hl : RelativeLaver j) :
    (⨆ a : MonPlus, ⨅ q : BPlus, gapValue j (Choice.words j p) a.val q.val) = ⊤ := by
  let Y := ⨆ a : MonPlus, ⨅ q : BPlus, gapValue j (Choice.words j p) a.val q.val
  by_contra hne
  have hy : Yᶜ ≠ ⊥ := fun he => hne (compl_eq_bot.mp he)
  obtain ⟨r, hr, hsub, z, hp, hc, hz⟩ := hl Tagged (alphabet U) (alphabet_finite U)
    p.y p.partition p.belongs Yᶜ hy
  have h := slow_captured j (Choice.words j p) (listsOf z) r hU
    (fun s e => (inf_le_inf le_top le_rfl).trans (p.chooses s e)) (p.captured z r hz)
  rw [valid_listsOf z hp hc, map_top, inf_top_eq] at h
  exact hr (bot_unique ((le_inf (show r ≤ Y from h) hsub).trans_eq inf_compl_eq_bot))

end Ultra.Laver
end Michael
