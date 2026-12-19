module

public import Michael.Forcing.Injections

/-!
# Choosing the first representative of a covered set

Repeated names are allowed in an enumeration. At index i retain the
part where its name belongs to the set and has not occurred earlier.
This gives an actual injection whenever the target contains a family
of pairwise distinct names indexed by the same well order.
-/

@[expose] public section

open Set BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open Michael.Internal

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def embedsValue (X Y : BVSet.{0,0} C) : C :=
  truth (embedsF (0 : Fin 2) 1) (fun e : Empty => nomatch e) ![X,Y]

theorem embedsValue_quotient (J : Order.Ideal C) [J.IsPrime] (X Y : BVSet.{0,0} C) :
    embeds (quotientName J X) (quotientName J Y) ↔ embedsValue X Y ∉ J := by
  have h := realize_iff_accepted J (embedsF (0 : Fin 2) 1)
    (fun e : Empty => nomatch e) ![X,Y]
  simpa [realize_embeds,embedsValue] using h

namespace Injection

variable {I : Type} [LinearOrder I] (a : I → BVSet.{0,0} C) (X : BVSet.{0,0} C)

/-- The join of all earlier repetitions. -/
noncomputable def previous (i : I) : C := ⨆ j : Iio i, (a i =ᴮ a j.val)

noncomputable def first (i : I) : C := (a i ∈ᴮ X) ⊓ (previous a i)ᶜ

theorem first_inside (r : C) : Inside (first a X) a r X :=
  fun _ => inf_le_right.trans inf_le_left

theorem first_lt {i j : I} (h : j < i) :
    first a X i ≤ (a i =ᴮ a j)ᶜ :=
  inf_le_right.trans (compl_le_compl (le_iSup_of_le (⟨j,h⟩ : Iio i) le_rfl))

theorem first_distinct (r : C) : Distinct (first a X) a r := by
  intro i j h
  apply disjoint_iff.mp
  apply le_compl_iff_disjoint_right.mp
  rcases lt_or_gt_of_ne h with hl | hl
  · rw [bvEq_symm]
    exact inf_le_right.trans (first_lt a X hl)
  · exact inf_le_left.trans (inf_le_right.trans (first_lt a X hl))

variable [WellFoundedLT I]

theorem first_refine (x : BVSet.{0,0} C) (i : I) :
    (x ∈ᴮ X) ⊓ (x =ᴮ a i) ≤ ⨆ j, first a X j ⊓ (x =ᴮ a j) := by
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    rw [← inf_top_eq ((x ∈ᴮ X) ⊓ (x =ᴮ a i)),← sup_compl_eq_top (x := previous a i),
      inf_sup_left]
    apply sup_le
    · rw [previous,inf_iSup_eq]
      refine iSup_le fun j => le_trans ?_ (ih j.val j.property)
      exact le_inf (inf_le_left.trans inf_le_left)
        ((inf_le_inf inf_le_right le_rfl).trans (bvEq_trans _ _ _))
    · exact le_iSup_of_le i (le_inf (le_inf
        (inf_le_left.trans (inf_comm _ _).le |>.trans (mem_congr_left _ _ _))
        inf_le_right) (inf_le_left.trans inf_le_right))

theorem first_covers (r : C)
    (hc : ∀ x : BVSet.{0,0} C, r ⊓ (x ∈ᴮ X) ≤ ⨆ i, (x =ᴮ a i)) :
    Covers (first a X) a r X := by
  intro x
  apply (le_inf inf_le_right (hc x)).trans
  rw [inf_iSup_eq]
  exact iSup_le (first_refine a X x)

theorem embed (b : I → BVSet.{0,0} C) (Y : BVSet.{0,0} C) (r : C)
    (hc : ∀ x : BVSet.{0,0} C, r ⊓ (x ∈ᴮ X) ≤ ⨆ i, (x =ᴮ a i))
    (hb : ∀ i, r ≤ (b i ∈ᴮ Y))
    (hd : ∀ i j, i ≠ j → r ≤ (b i =ᴮ b j)ᶜ) : r ≤ embedsValue X Y := by
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  apply (embedsValue_quotient J X Y).mp
  refine ⟨_,quotient_injection _ a b r X Y J hr (first_inside a X r)
    (fun i => inf_le_left.trans (hb i)) (first_covers a X r hc) (first_distinct a X r) ?_⟩
  intro i j hij
  exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp
    (inf_le_left.trans (inf_le_left.trans (hd i j hij))))

end Injection
end Michael.Forcing
