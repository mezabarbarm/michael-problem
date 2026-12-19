module

public import Michael.Forcing.Injections
import all BooleanValuedAnalysis.SetTheory.ZF.Powerset

/-! An explicitly indexed name for a restriction of an internal function. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet
open Michael.Internal

namespace Michael.Forcing

variable {C I : Type} [CompleteBooleanAlgebra C]

theorem functionValue_extensional (X Y : BVSet.{0,0} C) :
    Extensional (fun f => functionValue f X Y) := by
  intro f g
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨he,hf⟩ := (accepted_inf J).mp hr
  apply (functionValue_quotient J g X Y).mp
  rw [← (quotientName_eq J f g).mpr he]
  exact (functionValue_quotient J f X Y).mpr hf

theorem subsetValue_extensional_left (Z : BVSet.{0,0} C) :
    Extensional (fun X => subsetValue X Z) := by
  intro X Y
  change (X =ᴮ Y) ⊓ subsetValue X Z ≤ subsetValue Y Z
  rw [subsetValue_eq_iInf_mem Y Z]
  apply le_iInf
  intro a
  rw [le_himp_iff]
  have hm : (X =ᴮ Y) ⊓ (a ∈ᴮ Y) ≤ (a ∈ᴮ X) := by
    rw [bvEq_symm X Y]
    exact mem_congr_right _ _ _
  have hs : subsetValue X Z ⊓ (a ∈ᴮ X) ≤ (a ∈ᴮ Z) := by
    rw [subsetValue_eq_iInf_mem X Z]
    exact (inf_le_inf (iInf_le _ a) le_rfl).trans himp_inf_le
  exact (le_inf (inf_le_left.trans inf_le_right)
    ((inf_le_inf inf_le_left le_rfl).trans hm)).trans hs

theorem select_function_value (f D Y x : BVSet.{0,0} C) :
    ∃ y : BVSet.{0,0} C,
      functionValue f D Y ⊓ (x ∈ᴮ D) ≤ (y ∈ᴮ Y) ⊓ graphValue f x y := by
  have he : Extensional (fun y => (y ∈ᴮ Y) ⊓ graphValue f x y) := by
    intro y z
    exact le_inf
      ((inf_le_inf le_rfl inf_le_left).trans (mem_congr_left y z Y))
      ((inf_le_inf le_rfl inf_le_right).trans (graphValue_extensional_right f x y z))
  obtain ⟨y,hy⟩ := exists_maximum_of_extensional _ he
  exact ⟨y,(functionValue_total f D Y x).trans_eq hy.symm⟩

theorem pair_family_subset (w : I → C) (a b : I → BVSet.{0,0} C) (f : BVSet.{0,0} C)
    (h : ∀ i,w i ≤ graphValue f (a i) (b i)) :
    subsetValue (Injection.pairs w a b) f = ⊤ := by
  apply top_unique
  rw [subsetValue_eq_iInf_mem]
  apply le_iInf
  intro z
  rw [le_himp_iff,top_inf_eq,Injection.pairs,mem_mk]
  apply iSup_le
  intro i
  rw [bvEq_symm z (ordered (a i) (b i))]
  exact (le_inf inf_le_right (inf_le_left.trans (h i))).trans (mem_congr_left _ _ _)

theorem restriction_weights_cover (r : C) (X : BVSet.{0,0} C)
    (a : I → BVSet.{0,0} C)
    (ha : ∀ x,r ⊓ (x ∈ᴮ X) ≤ ⨆ i,(x =ᴮ a i)) :
    Injection.Covers (fun i => r ⊓ (a i ∈ᴮ X)) a r X := by
  intro x
  have h : r ⊓ (x ∈ᴮ X) ≤
      r ⊓ (x ∈ᴮ X) ⊓ (⨆ i,(x =ᴮ a i)) := le_inf le_rfl (ha x)
  apply h.trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro i
  apply le_iSup_of_le i
  exact le_inf
    (le_inf (inf_le_left.trans inf_le_left)
      ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (mem_congr_left _ _ _)))
    inf_le_right

/-- The graph is a set with exactly the given index type. Its subset
relation to the original graph holds on the whole Boolean algebra. -/
theorem select_function_table (f D X Y : BVSet.{0,0} C) (r : C)
    (hr : r ≤ functionValue f D Y) (hXD : r ≤ subsetValue X D)
    (a : I → BVSet.{0,0} C)
    (ha : ∀ x,r ⊓ (x ∈ᴮ X) ≤ ⨆ i,(x =ᴮ a i)) :
    ∃ b : I → BVSet.{0,0} C,
      (∀ i,r ⊓ (a i ∈ᴮ X) ≤ (b i ∈ᴮ Y)) ∧
      subsetValue (Injection.pairs (fun i => r ⊓ (a i ∈ᴮ X)) a b) f = ⊤ ∧
      r ≤ functionValue (Injection.pairs (fun i => r ⊓ (a i ∈ᴮ X)) a b) X Y := by
  choose b hb using fun i => select_function_value f D Y (a i)
  let w : I → C := fun i => r ⊓ (a i ∈ᴮ X)
  have hD (i : I) : w i ≤ (a i ∈ᴮ D) := by
    have h := hXD
    rw [subsetValue_eq_iInf_mem] at h
    exact le_himp_iff.mp (h.trans (iInf_le _ (a i)))
  have hs (i : I) : w i ≤ (b i ∈ᴮ Y) ⊓ graphValue f (a i) (b i) :=
    (le_inf (inf_le_left.trans hr) (hD i)).trans (hb i)
  refine ⟨b,fun i => (hs i).trans inf_le_left,
    pair_family_subset w a b f (fun i => (hs i).trans inf_le_right),?_⟩
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr'
  apply (functionValue_quotient J _ X Y).mp
  apply Injection.quotient_function w a b r X Y J hr'
  · intro i
    exact inf_le_right.trans inf_le_right
  · intro i
    exact (inf_le_right.trans (hs i)).trans inf_le_left
  · exact restriction_weights_cover r X a ha
  · intro i j
    let t := r ⊓ w i ⊓ w j ⊓ (a i =ᴮ a j)
    have hφ : t ≤ functionValue f D Y :=
      inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hr))
    have hx : t ≤ (a i ∈ᴮ D) :=
      (inf_le_left.trans (inf_le_left.trans inf_le_right)).trans (hD i)
    have hi : t ≤ graphValue f (a i) (b i) :=
      (inf_le_left.trans (inf_le_left.trans inf_le_right)).trans ((hs i).trans inf_le_right)
    have hj : t ≤ graphValue f (a i) (b j) := by
      have he : t ≤ (a j =ᴮ a i) := by
        rw [bvEq_symm]
        exact inf_le_right
      exact (le_inf he ((inf_le_left.trans inf_le_right).trans ((hs j).trans inf_le_right))).trans
        (graphValue_extensional_left f (b j) (a j) (a i))
    exact (le_inf (le_inf (le_inf hφ hx) hi) hj).trans (functionValue_unique f D Y _ _ _)

end Michael.Forcing
