module

public import Michael.Forcing.Generic
public import Michael.Forcing.Translate
import all BooleanValuedAnalysis.SetTheory.ZF.Powerset

/-! Inclusion of checked sets and transport of arbitrary named subsets. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet

namespace Michael.Forcing

universe u v w

variable {C : Type v} {D : Type w} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

theorem mem_check_mono {a b : PSet.{u}} (h : a ⊆ b) (x : BVSet.{u,v} C) :
    (x ∈ᴮ check a) ≤ (x ∈ᴮ check b) := by
  cases a with
  | mk I a =>
    rw [check_mk,mem_mk]
    apply iSup_le
    intro i
    rw [top_inf_eq]
    have hm : ((check (a i) : BVSet.{u,v} C) ∈ᴮ check b) = ⊤ :=
      check_mem_top_of_mem (PSet.mem_of_subset h ⟨i,PSet.Equiv.refl _⟩)
    have he := mem_congr_left (check (a i)) x (check b)
    rwa [bvEq_symm _ x,hm,inf_top_eq] at he

theorem mem_checked_ordinal_mono {a b : Ordinal.{u}} (h : a ≤ b) (x : BVSet.{u,v} C) :
    (x ∈ᴮ check a.toPSet) ≤ (x ∈ᴮ check b.toPSet) := by
  apply mem_check_mono
  apply PSet.subset_iff.mpr
  intro t ht
  obtain ⟨γ,hγ,he⟩ := Ordinal.mem_toPSet_iff.mp ht
  exact Ordinal.mem_toPSet_iff.mpr ⟨γ,hγ.trans_le h,he⟩

theorem subsetValue_eq_top_iff (X Y : BVSet.{u,v} C) :
    subsetValue X Y = ⊤ ↔ ∀ x,(x ∈ᴮ X) ≤ (x ∈ᴮ Y) := by
  rw [subsetValue_eq_iInf_mem,iInf_eq_top]
  simp only [himp_eq_top_iff]

theorem translate_subset (j : CompleteLatticeHom C D) (X Y : BVSet.{u,v} C) :
    subsetValue (translate j X) (translate j Y) = j (subsetValue X Y) := by
  unfold subsetValue
  exact translate_boundedForall j X (fun z => translate_mem j z Y)

theorem translated_mem_mono (j : CompleteLatticeHom C D) (X Y : BVSet.{u,v} C)
    (h : ∀ x,(x ∈ᴮ X) ≤ (x ∈ᴮ Y)) (z : BVSet.{u,w} D) :
    (z ∈ᴮ translate j X) ≤ (z ∈ᴮ translate j Y) := by
  apply (subsetValue_eq_top_iff _ _).mp _ z
  rw [translate_subset,(subsetValue_eq_top_iff X Y).mpr h,map_top]

end Michael.Forcing
