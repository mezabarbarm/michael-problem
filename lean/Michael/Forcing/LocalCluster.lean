module

public import Michael.Ultra.UltraLimit
public import Michael.First.Graph
public import Michael.Forcing.Region

/-! Boolean cluster points on an arbitrary event, with locally finite alphabets. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet
open Michael.First Michael.Ultra.Cover

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem local_cluster (r : C) (A : ℕ → ℕ → C)
    (hA : ∀ i,LocallyFiniteAlphabet (A i)) (u : ℕ → DigitName C)
    (hu : ∀ n i k,r ⊓ (u n).val i k ≤ A i k) :
    ∃ v : DigitName C,(∀ i k,r ⊓ v.val i k ≤ A i k) ∧ ∀ k m : ℕ,
      r ≤ ⨆ n ≥ k,⨅ i < m,same (v.val i) ((u n).val i) := by
  let j := Region.clip r
  have ha : ∀ i,LocallyFiniteAlphabet (fun k => j (A i k)) := fun i => (hA i).hom j
  have hvalid (n : ℕ) : Valid (fun i k => j (A i k))
      (fun i k => j ((u n).val i k)) := by
    refine ⟨fun i => ((u n).property i).hom j,fun i k => ?_⟩
    exact (Region.clip_mono r).mpr (hu n i k)
  obtain ⟨w,hw,hcluster⟩ := cluster (fun i k => j (A i k)) ha
    (fun n i k => j ((u n).val i k)) hvalid
  have ht (i : ℕ) : r ≤ ⨆ k,(w i k).val := by
    have h := congrArg Subtype.val (hw.part i).1
    rw [Set.Iic.coe_iSup] at h
    change (⨆ k,(w i k).val) = r at h
    exact h.ge
  have hd (i a b : ℕ) (hab : a ≠ b) :
      r ⊓ ((w i a).val ⊓ (w i b).val) = ⊥ := by
    have h := congrArg Subtype.val ((hw.part i).2 a b hab)
    change (w i a).val ⊓ (w i b).val = ⊥ at h
    rw [h,inf_bot_eq]
  obtain ⟨v,hv⟩ := extend_digits (fun i k => (w i k).val) ht hd
  have he (i k : ℕ) : j (v.val i k) = w i k := by
    apply Subtype.ext
    change r ⊓ v.val i k = (w i k).val
    rw [← hv,inf_eq_right.mpr (w i k).property]
  refine ⟨v,fun i k => ?_,fun k m => ?_⟩
  · have h := hw.sub i k
    rw [← he i k] at h
    exact (Region.clip_mono r).mp h
  · have h : j (⨆ n ≥ k,⨅ i < m,same (v.val i) ((u n).val i)) = ⊤ := by
      simpa only [map_iSup,map_iInf,same,map_inf,he] using hcluster k m
    have h' := congrArg Subtype.val h
    change r ⊓ _ = r at h'
    exact inf_eq_left.mp h'

end Michael.Forcing
