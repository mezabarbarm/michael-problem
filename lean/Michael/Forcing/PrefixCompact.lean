module

public import Michael.Forcing.Cylinders

/-! Finite subcovers by cylinders for closed Boolean sets with locally finite coordinate bounds. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First Michael.Ultra.Cover
open Michael.Ultra.Laver (graphDigit)

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

def PrefixClosed (K : BVSet.{0,0} C) : Prop :=
  ∀ v : DigitName C,(⨅ m : ℕ,⨆ u : DigitName C,
    (graph u.val ∈ᴮ K) ⊓ prefixAgree v u m) ≤ (graph v.val ∈ᴮ K)

theorem cluster_in_closed (K : BVSet.{0,0} C) (hK : PrefixClosed K)
    (A : ℕ → ℕ → C) (hA : ∀ i,LocallyFiniteAlphabet (A i))
    (hb : ∀ (x : BVSet.{0,0} C) i k,(x ∈ᴮ K) ⊓ graphDigit x i k ≤ A i k)
    (r : C) (u : ℕ → DigitName C) (hu : ∀ n,r ≤ (graph (u n).val ∈ᴮ K)) :
    ∃ v : DigitName C,r ≤ (graph v.val ∈ᴮ K) ∧ ∀ k m : ℕ,
      r ≤ ⨆ n ≥ k,prefixAgree v (u n) m := by
  have hbound (n i k : ℕ) : r ⊓ (u n).val i k ≤ A i k := by
    have h := (inf_le_inf (hu n) le_rfl).trans (hb (graph (u n).val) i k)
    simpa only [graph_digit] using h
  obtain ⟨v,_,hv⟩ := local_cluster r A hA u hbound
  refine ⟨v,?_,hv⟩
  apply le_trans (b := ⨅ m : ℕ,⨆ a : DigitName C,
    (graph a.val ∈ᴮ K) ⊓ prefixAgree v a m) _ (hK v)
  apply le_iInf
  intro m
  have h : r ≤ r ⊓ (⨆ n ≥ 0,prefixAgree v (u n) m) := le_inf le_rfl (hv 0 m)
  apply h.trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro n
  rw [inf_iSup_eq]
  apply iSup_le
  intro _
  exact le_iSup_of_le (u n) (inf_le_inf (hu n) le_rfl)

noncomputable def finiteCoverValue (K : BVSet.{0,0} C)
    (s : ℕ → CylinderWord) (w : ℕ → C) (N : ℕ) : C :=
  ⨅ x : BVSet.{0,0} C,(x ∈ᴮ K) ⇨ finiteCylinderCover s w N x

theorem finiteCoverValue_compl (K : BVSet.{0,0} C)
    (s : ℕ → CylinderWord) (w : ℕ → C) (N : ℕ) :
    (finiteCoverValue K s w N)ᶜ =
      ⨆ x : BVSet.{0,0} C,(x ∈ᴮ K) ⊓ (finiteCylinderCover s w N x)ᶜ := by
  simp only [finiteCoverValue,compl_iInf,himp_eq,compl_sup,compl_compl]
  exact iSup_congr fun _ => inf_comm _ _

theorem escape_finite (K : BVSet.{0,0} C)
    (hreal : ∀ x,(x ∈ᴮ K) ≤ (x ∈ᴮ graphSpace C))
    (s : ℕ → CylinderWord) (w : ℕ → C) (N : ℕ)
    (r : C) (hr : r ≤ (finiteCoverValue K s w N)ᶜ) :
    ∃ u : DigitName C,r ≤ (graph u.val ∈ᴮ K) ⊓
      (finiteCylinderCover s w N (graph u.val))ᶜ := by
  have hφ : Extensional (fun x : BVSet.{0,0} C =>
      (x ∈ᴮ K) ⊓ (finiteCylinderCover s w N x)ᶜ) := by
    intro x y
    exact le_inf ((inf_le_inf le_rfl inf_le_left).trans (mem_congr_left _ _ _))
      ((inf_le_inf le_rfl inf_le_right).trans
        (extensional_compl (finiteCylinderCover_extensional s w N) x y))
  obtain ⟨x,hx⟩ := exists_maximum_of_extensional _ hφ
  rw [finiteCoverValue_compl,← hx] at hr
  obtain ⟨u,hu⟩ := real_graph_on x r ((hr.trans inf_le_left).trans (hreal x))
  exact ⟨u,(le_inf hu hr).trans (hφ x (graph u.val))⟩

theorem finite_cylinder_subcover (K : BVSet.{0,0} C)
    (hreal : ∀ x,(x ∈ᴮ K) ≤ (x ∈ᴮ graphSpace C)) (hclosed : PrefixClosed K)
    (A : ℕ → ℕ → C) (hA : ∀ i,LocallyFiniteAlphabet (A i))
    (hb : ∀ (x : BVSet.{0,0} C) i k,(x ∈ᴮ K) ⊓ graphDigit x i k ≤ A i k)
    (s : ℕ → CylinderWord) (w : ℕ → C) (r : C)
    (hc : ∀ x,r ⊓ (x ∈ᴮ K) ≤ ⨆ n,w n ⊓ cylinder x (s n)) :
    r ≤ ⨆ N,finiteCoverValue K s w N := by
  by_contra hn
  let b := r ⊓ (⨆ N,finiteCoverValue K s w N)ᶜ
  have hbne : b ≠ ⊥ := by
    intro h
    apply hn
    change r ⊓ (⨆ N,finiteCoverValue K s w N)ᶜ = ⊥ at h
    rw [← _root_.sdiff_eq] at h
    exact _root_.sdiff_eq_bot_iff.mp h
  have hbad (N : ℕ) : b ≤ (finiteCoverValue K s w N)ᶜ :=
    inf_le_right.trans (compl_le_compl (le_iSup (finiteCoverValue K s w) N))
  choose u hu using fun N => escape_finite K hreal s w N b (hbad N)
  obtain ⟨v,hv,hcluster⟩ := cluster_in_closed K hclosed A hA hb b u
    (fun n => (hu n).trans inf_le_left)
  have havoid (n : ℕ) : b ⊓ (w n ⊓ cylinder (graph v.val) (s n)) ≤ ⊥ := by
    have h : b ⊓ (w n ⊓ cylinder (graph v.val) (s n)) ≤
        (b ⊓ (w n ⊓ cylinder (graph v.val) (s n))) ⊓
          (⨆ j ≥ n+1,prefixAgree v (u j) (s n).1) :=
      le_inf le_rfl (inf_le_left.trans (hcluster (n+1) (s n).1))
    apply h.trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro j
    rw [inf_iSup_eq]
    apply iSup_le
    intro hj
    have hm : (b ⊓ (w n ⊓ cylinder (graph v.val) (s n))) ⊓
        prefixAgree v (u j) (s n).1 ≤ cylinder (graph (u j).val) (s n) :=
      (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans
        (prefix_cylinder v (u j) (s n).1 (s n) le_rfl)
    have hcover : (b ⊓ (w n ⊓ cylinder (graph v.val) (s n))) ⊓
        prefixAgree v (u j) (s n).1 ≤ finiteCylinderCover s w j (graph (u j).val) :=
      le_iSup_of_le n (le_iSup_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hj)
        (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left)) hm))
    have hnot : (b ⊓ (w n ⊓ cylinder (graph v.val) (s n))) ⊓
        prefixAgree v (u j) (s n).1 ≤ (finiteCylinderCover s w j (graph (u j).val))ᶜ :=
      (inf_le_left.trans inf_le_left).trans ((hu j).trans inf_le_right)
    exact (le_inf hcover hnot).trans_eq inf_compl_eq_bot
  have hcov : b ≤ ⨆ n,w n ⊓ cylinder (graph v.val) (s n) :=
    (le_inf inf_le_left hv).trans (hc (graph v.val))
  apply hbne
  apply bot_unique
  calc
    b = b ⊓ (⨆ n,w n ⊓ cylinder (graph v.val) (s n)) := (inf_eq_left.mpr hcov).symm
    _ ≤ ⊥ := by rw [inf_iSup_eq]; exact iSup_le havoid

end Michael.Forcing
