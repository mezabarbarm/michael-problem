module

public import Michael.Forcing.PrefixGraphs

/-! All finite digit choices, with their Boolean membership values. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First Michael.Ultra.Cover

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem cylinder_append (u : DigitName C) (m : ℕ) (s : Fin m → ℕ) (k : ℕ) :
    cylinder (graph u.val) ⟨m,s⟩ ⊓ u.val m k =
      cylinder (graph u.val) ⟨m+1,Fin.snoc s k⟩ := by
  simp only [cylinder_graph]
  apply le_antisymm
  · apply le_iInf
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last,Fin.val_last] using (inf_le_right :
        (⨅ j : Fin m,u.val j.val (s j)) ⊓ u.val m k ≤ u.val m k)
    · simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using
        (inf_le_left.trans (iInf_le (fun j : Fin m => u.val j.val (s j)) j))
  · apply le_inf
    · exact le_iInf fun j => by
        simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using
          iInf_le (fun i : Fin (m+1) => u.val i.val ((Fin.snoc s k : Fin (m+1) → ℕ) i)) j.castSucc
    · simpa only [Fin.snoc_last,Fin.val_last] using
        iInf_le (fun i : Fin (m+1) => u.val i.val ((Fin.snoc s k : Fin (m+1) → ℕ) i)) (Fin.last m)

theorem cylinders_cover (u : DigitName C) (m : ℕ) :
    (⨆ s : Fin m → ℕ,cylinder (graph u.val) ⟨m,s⟩) = ⊤ := by
  induction m with
  | zero => simp [cylinder_graph]
  | succ m ih =>
    apply top_unique
    have he : (⊤ : C) = (⨆ s : Fin m → ℕ,cylinder (graph u.val) ⟨m,s⟩) ⊓
        (⨆ k,u.val m k) := by rw [ih,(u.property m).1,top_inf_eq]
    rw [he,iSup_inf_eq]
    apply iSup_le
    intro s
    rw [inf_iSup_eq]
    apply iSup_le
    intro k
    rw [cylinder_append]
    exact le_iSup (fun t : Fin (m+1) → ℕ => cylinder (graph u.val) ⟨m+1,t⟩) (Fin.snoc s k)

theorem cylinders_disjoint (u : DigitName C) (m : ℕ) (s t : Fin m → ℕ) (hst : s ≠ t) :
    cylinder (graph u.val) ⟨m,s⟩ ⊓ cylinder (graph u.val) ⟨m,t⟩ = ⊥ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hst
  rw [cylinder_graph,cylinder_graph]
  exact bot_unique ((inf_le_inf (iInf_le _ i) (iInf_le _ i)).trans_eq
    ((u.property i.val).2 _ _ hi))

theorem cylinder_partition (u : DigitName C) (m : ℕ) :
    Partition (fun s : Fin m → ℕ => cylinder (graph u.val) ⟨m,s⟩) :=
  ⟨cylinders_cover u m,cylinders_disjoint u m⟩

theorem cylinders_agree (u v : DigitName C) (m : ℕ) (s : Fin m → ℕ) :
    cylinder (graph u.val) ⟨m,s⟩ ⊓ cylinder (graph v.val) ⟨m,s⟩ ≤ prefixAgree u v m := by
  rw [cylinder_graph,cylinder_graph]
  apply le_iInf
  intro i
  apply le_iInf
  intro hi
  exact le_iSup_of_le (s ⟨i,hi⟩) (inf_le_inf
    (iInf_le (fun j : Fin m => u.val j.val (s j)) ⟨i,hi⟩)
    (iInf_le (fun j : Fin m => v.val j.val (s j)) ⟨i,hi⟩))

theorem prefix_cylinders (u v : DigitName C) (m : ℕ) :
    prefixAgree u v m = ⨆ s : Fin m → ℕ,
      cylinder (graph u.val) ⟨m,s⟩ ⊓ cylinder (graph v.val) ⟨m,s⟩ := by
  apply le_antisymm
  · rw [← inf_top_eq (prefixAgree u v m),← cylinders_cover u m,inf_iSup_eq]
    apply iSup_le
    intro s
    exact le_iSup_of_le s (le_inf inf_le_right (prefix_cylinder u v m ⟨m,s⟩ le_rfl))
  · exact iSup_le (cylinders_agree u v m)

end Michael.Forcing
