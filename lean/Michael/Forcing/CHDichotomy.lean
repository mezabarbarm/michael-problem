module

public import Michael.Forcing.InjectionCover
public import Michael.Forcing.Omega
public import Michael.Ordinals

/-!
# Internal cardinal dichotomy below omega one

On the part where a list exhausts a set, first representatives give
an injection into omega. On the complementary part every list misses
an element. The Boolean maximum principle and well-founded recursion
then select omega one many pairwise different names in the set.
-/

@[expose] public section

open Set Cardinal BooleanValued BooleanValued.BVSet Michael.Internal

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

namespace Dichotomy

variable (X : BVSet.{0,0} C)

noncomputable def missing (f : ℕ → BVSet.{0,0} C) (x : BVSet.{0,0} C) : C :=
  (x ∈ᴮ X) ⊓ (⨆ n, (x =ᴮ f n))ᶜ

noncomputable def gap (f : ℕ → BVSet.{0,0} C) : C := ⨆ x, missing X f x

noncomputable def large : C := ⨅ f, gap X f

theorem extensional_missing (f : ℕ → BVSet.{0,0} C) : Extensional (missing X f) := by
  intro x y
  apply le_inf ((inf_le_inf le_rfl inf_le_left).trans (mem_congr_left x y X))
  apply le_compl_iff_disjoint_right.mpr
  rw [disjoint_iff,inf_iSup_eq,iSup_eq_bot]
  intro n
  apply bot_unique
  apply le_trans _ (inf_compl_eq_bot (a := ⨆ n, (x =ᴮ f n))).le
  exact le_inf (le_iSup_of_le n ((inf_le_inf inf_le_left le_rfl).trans (bvEq_trans _ _ _)))
    (inf_le_left.trans (inf_le_right.trans inf_le_right))

theorem covered (f : ℕ → BVSet.{0,0} C) (x : BVSet.{0,0} C) :
    (gap X f)ᶜ ⊓ (x ∈ᴮ X) ≤ ⨆ n, (x =ᴮ f n) := by
  rw [← compl_compl (⨆ n, (x =ᴮ f n)),le_compl_iff_disjoint_right,disjoint_iff,inf_assoc]
  exact bot_unique ((inf_le_inf le_rfl (show missing X f x ≤ gap X f from le_iSup _ x)).trans_eq
    compl_inf_eq_bot)

theorem small_embed : (large X)ᶜ ≤ embedsValue X BVSet.omega := by
  rw [large,compl_iInf]
  apply iSup_le
  intro f
  apply Injection.embed f X (fun i : ℕ => check (i : Ordinal.{0}).toPSet)
    BVSet.omega _ (covered X f)
  · intro i
    rw [checked_nat_mem_omega]
    exact le_top
  · intro i j hij
    rw [check_bvEq_bot_of_not_equiv (fun h =>
      hij (Nat.cast_injective (R := Ordinal.{0}) (Ordinal.toZFSet_injective (ZFSet.eq.mpr h)))),
      compl_bot]
    exact le_top

theorem fresh (i : OmegaOne) (f : ∀ j : OmegaOne, j < i → BVSet.{0,0} C) :
    ∃ x, large X ≤ (x ∈ᴮ X) ∧ ∀ j, ∀ h : j < i, large X ≤ (x =ᴮ f j h)ᶜ := by
  classical
  obtain ⟨e⟩ := show Nonempty (↥(Iio i) ↪ ℕ) from
    (le_aleph0_iff_set_countable.mpr (countable_Iio_omegaOne i)).trans_eq mk_nat.symm
  let g := Function.extend e (fun j : Iio i => f j.val j.property) (fun _ => ∅)
  obtain ⟨x,hx⟩ := exists_maximum_of_extensional _ (extensional_missing X g)
  have h : large X ≤ missing X g x := (iInf_le (gap X) g).trans_eq hx.symm
  refine ⟨x,h.trans inf_le_left,fun j hj => (h.trans inf_le_right).trans (compl_le_compl ?_)⟩
  apply le_iSup_of_le (e ⟨j,hj⟩)
  rw [show g (e ⟨j,hj⟩) = f j hj from e.injective.extend_apply _ _ _]

theorem many : ∃ b : OmegaOne → BVSet.{0,0} C, (∀ i, large X ≤ (b i ∈ᴮ X)) ∧
    ∀ i j, i ≠ j → large X ≤ (b i =ᴮ b j)ᶜ := by
  choose step hs using fresh X
  let b := (wellFounded_lt (α := OmegaOne)).fix (C := fun _ => BVSet.{0,0} C) step
  have h (i : OmegaOne) : large X ≤ (b i ∈ᴮ X) ∧ ∀ j < i, large X ≤ (b i =ᴮ b j)ᶜ := by
    rw [show b i = step i (fun j _ => b j) from WellFounded.fix_eq _ _ _]
    exact hs i (fun j _ => b j)
  refine ⟨b,fun i => (h i).1,?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hl | hl
  · rw [bvEq_symm]
    exact (h j).2 i hl
  · exact (h i).2 j hl

theorem either_embed (Y : BVSet.{0,0} C) (a : OmegaOne → BVSet.{0,0} C)
    (hc : ∀ x, (x ∈ᴮ Y) ≤ ⨆ i, (x =ᴮ a i)) :
    embedsValue X BVSet.omega ⊔ embedsValue Y X = ⊤ := by
  obtain ⟨b,hb,hd⟩ := many X
  apply top_unique
  rw [← compl_sup_eq_top (x := large X)]
  exact sup_le_sup (small_embed X)
    (Injection.embed a Y b X (large X) (fun x => inf_le_right.trans (hc x)) hb hd)

theorem quotient (Y : BVSet.{0,0} C) (a : OmegaOne → BVSet.{0,0} C)
    (hc : ∀ x, (x ∈ᴮ Y) ≤ ⨆ i, (x =ᴮ a i)) (J : Order.Ideal C) [hJ : J.IsPrime] :
    embeds (quotientName J X) (quotientName J BVSet.omega) ∨
      embeds (quotientName J Y) (quotientName J X) := by
  rw [embedsValue_quotient,embedsValue_quotient,← accepted_sup,either_embed X Y a hc]
  exact hJ.toIsProper.top_notMem

end Dichotomy
end Michael.Forcing
