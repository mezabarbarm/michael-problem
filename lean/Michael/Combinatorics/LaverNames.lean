module

public import Michael.Combinatorics.LaverGlobal
public import Michael.Forcing.Generic

/-!
# The generic rows as Boolean names

A row name is obtained by mixing over the possible next entries. Each
finite level is a Boolean partition. The name need not equal any one
checked entry on the whole Boolean region.
-/

@[expose] public section

open Set
open BooleanValued BooleanValued.BVSet
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry}

/-- Boolean value of `row i = e`. -/
noncomputable def rowValue (i : ℕ) (e : Entry) : Completion (Laver U) :=
  ⨆ s : {s : Node // s.length = i}, hit (e :: s.val)

theorem hit_le_rowValue (s : Node) (e : Entry) :
    hit (U := U) (e :: s) ≤ rowValue s.length e :=
  le_iSup_of_le (⟨s, rfl⟩ : {t : Node // t.length = s.length}) le_rfl

theorem rowValue_cover (U : Ultrafilter Entry) (i : ℕ) :
    (⨆ e, rowValue (U := U) i e) = ⊤ := by
  apply top_unique
  rw [← hit_level U (i + 1)]
  apply iSup_le
  rintro ⟨t, ht⟩
  cases t with
  | nil => simp at ht
  | cons e s =>
    have hs : s.length = i := Nat.succ.inj ht
    exact le_iSup_of_le e (le_iSup_of_le (⟨s, hs⟩ : {s : Node // s.length = i}) le_rfl)

theorem rowValue_disjoint (i : ℕ) (e f : Entry) (hne : e ≠ f) :
    rowValue (U := U) i e ⊓ rowValue i f = ⊥ := by
  apply disjoint_iff.mp
  apply iSup_disjoint_iff.mpr
  intro s
  apply disjoint_iSup_iff.mpr
  intro t
  exact hit_disjoint (by simp only [List.length_cons, s.property, t.property])
    (fun h => hne (List.cons.inj h).1)

theorem hit_of_invalid {t : Node} (h : ¬ t.Pairwise (fun x y => y.m < x.m)) :
    hit (U := U) t = ⊥ := by
  apply bot_unique
  apply iSup_le
  intro P
  exact (h (List.Pairwise.sublist P.property.sublist (P.val.increasing _ P.val.root))).elim

/-- A concrete Boolean name for the i-th generic row. -/
noncomputable def rowName (U : Ultrafilter Entry) (i : ℕ) :
    BVSet.{0,0} (Completion (Laver U)) :=
  mixture (rowValue i) (fun e => check (code e))

theorem rowValue_le_name (U : Ultrafilter Entry) (i : ℕ) (e : Entry) :
    rowValue (U := U) i e ≤ (rowName U i =ᴮ check (code e)) :=
  coefficient_le_bvEq_mixture (rowValue i) (fun e => check (code e))
    (coefficients_compatible_of_pairwise_disjoint _ _ (rowValue_disjoint i)) e

theorem rowName_eq (U : Ultrafilter Entry) (i : ℕ) (e : Entry) :
    (rowName U i =ᴮ check (code e)) = rowValue i e := by
  refine le_antisymm ?_ (rowValue_le_name U i e)
  let x := rowName U i
  have he : (x =ᴮ check (code e)) = (x =ᴮ check (code e)) ⊓ ⨆ f, rowValue i f := by
    rw [rowValue_cover, inf_top_eq]
  rw [show (rowName U i =ᴮ check (code e)) = _ from he, inf_iSup_eq]
  apply iSup_le
  intro f
  by_cases h : e = f
  · subst f
    exact inf_le_right
  · have hb : (check (𝔹 := Completion (Laver U)) (code e) =ᴮ check (code f)) = ⊥ :=
      check_bvEq_bot_of_not_equiv (fun heq => h (code_injective heq))
    have hle : (x =ᴮ check (code e)) ⊓ rowValue i f ≤
        (check (code e) =ᴮ check (code f)) := by
      rw [bvEq_symm x (check (code e))]
      exact (inf_le_inf le_rfl (rowValue_le_name U i f)).trans (bvEq_trans _ x _)
    exact (hle.trans_eq hb).trans bot_le

/-- The row names are forced to have strictly increasing lengths. -/
theorem rowName_increasing (U : Ultrafilter Entry) (i : ℕ) :
    (⨆ p : {p : Entry × Entry // p.1.m < p.2.m},
      (rowName U i =ᴮ check (code p.val.1)) ⊓
      (rowName U (i + 1) =ᴮ check (code p.val.2))) = ⊤ := by
  simp only [rowName_eq]
  apply top_unique
  rw [← hit_level U (i + 2)]
  apply iSup_le
  rintro ⟨t, ht⟩
  match t with
  | [] => simp at ht
  | [_] => simp at ht
  | f :: e :: s =>
    have hlen : s.length = i := Nat.succ.inj (Nat.succ.inj ht)
    by_cases h : e.m < f.m
    · refine le_iSup_of_le (⟨(e, f), h⟩ : {p : Entry × Entry // p.1.m < p.2.m}) ?_
      refine le_inf ?_ ?_
      · exact (hit_mono (List.suffix_cons _ _)).trans
          (le_iSup_of_le (⟨s, hlen⟩ : {t : Node // t.length = i}) le_rfl)
      · exact le_iSup_of_le
          (⟨e :: s, congrArg Nat.succ hlen⟩ : {t : Node // t.length = i + 1}) le_rfl
    · have hinv : ¬ (f :: e :: s).Pairwise (fun x y => y.m < x.m) :=
        fun hp => h ((List.pairwise_cons.mp hp).1 e List.mem_cons_self)
      exact (hit_of_invalid hinv).le.trans bot_le

abbrev FiniteList (i : ℕ) (e : Entry) :=
  {D : Finset (DigitWord e.m) // D ⊆ e.L ∧ D.card ≤ i + 1}

/-- Ground code for the allowed subfamilies of the i-th row when that row
has been decided as `e`. -/
noncomputable def listCode (i : ℕ) (e : Entry) : PSet.{0} :=
  PSet.mk (FiniteList i e) (fun D => code D.val)

noncomputable def nameLabels (z : ℕ → BVSet.{0,0} (Completion (Laver U))) : RowLabels U :=
  fun s _ D => z s.length =ᴮ check (code D.val)

/-- Row uniformity for an arbitrary sequence of names, with the finite
alphabet itself determined by the generic row. -/
theorem row_uniformity_names (hU : HasProperties U)
    (z : ℕ → BVSet.{0,0} (Completion (Laver U))) :
    (⨅ i : ℕ, ⨅ e : Entry, (rowName U i =ᴮ check (code e)) ⇨
      (z i ∈ᴮ check (listCode i e))) ≤
    ⨆ a : MonPlus, ⨅ q : BPlus, eventualRows (rowTest (nameLabels z) a.val q.val) := by
  apply le_trans _ (row_uniformity hU (nameLabels z))
  apply le_iInf
  intro s
  apply le_iInf
  intro e
  apply iInf_le_of_le s.length
  apply iInf_le_of_le e
  rw [rowName_eq]
  simp only [listCode, check_mk, mem_mk, top_inf_eq]
  apply le_himp_iff.mpr
  exact (inf_le_inf le_rfl (hit_le_rowValue s e)).trans (le_himp_iff.mp le_rfl)

end Michael.Ultra.Laver
