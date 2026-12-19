module

public import Michael.Forcing.FunctionNames

/-!
# Weighted families of ordered pairs as internal injections

The source and target families may vary on Boolean pieces. The proof
handles arbitrary mixed elements of the graph by refining their cover
and mixing both coordinates over the same partition. No completeness
is assumed of the prime filter defining the quotient.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.Internal

namespace Michael.Forcing

variable {C I : Type} [CompleteBooleanAlgebra C]

namespace Injection

variable (w : I → C) (a b : I → BVSet.{0,0} C)

def pairs : BVSet.{0,0} C := BVSet.mk I (fun i => ordered (a i) (b i)) w

noncomputable def edge (x y : BVSet.{0,0} C) : C :=
  ⨆ i, w i ⊓ ((x =ᴮ a i) ⊓ (y =ᴮ b i))

theorem graphValue_pairs (x y : BVSet.{0,0} C) :
    graphValue (pairs w a b) x y = edge w a b x y := by
  simp only [graphValue,pairs,mem_mk,bvEq_ordered,edge]

theorem edge_swap (x y : BVSet.{0,0} C) :
    edge w a b x y = edge w b a y x :=
  iSup_congr fun i => congrArg (fun z => w i ⊓ z) (inf_comm _ _)

theorem pairs_decompose (p : BVSet.{0,0} C) :
    ∃ x y, (p ∈ᴮ pairs w a b) ≤ (p =ᴮ ordered x y) := by
  let f (i : I) := w i ⊓ (p =ᴮ ordered (a i) (b i))
  obtain ⟨T,v,k,hv,hk⟩ := exists_partition_of_iSup.{0,0,0} f
  obtain ⟨x,hx⟩ := exists_mixture v (a ∘ k)
    (coefficients_compatible_of_pairwise_disjoint v _ hv.1)
  obtain ⟨y,hy⟩ := exists_mixture v (b ∘ k)
    (coefficients_compatible_of_pairwise_disjoint v _ hv.1)
  refine ⟨x,y,?_⟩
  change (⨆ i,f i) ≤ _
  rw [← hv.2]
  apply iSup_le
  intro t
  apply (le_inf ((hk t).trans inf_le_right) _).trans (bvEq_trans _ _ _)
  rw [bvEq_symm,bvEq_ordered]
  exact le_inf (hx t) (hy t)

variable (r : C) (X Y : BVSet.{0,0} C)

def Inside : Prop := ∀ i, r ⊓ w i ≤ (a i ∈ᴮ X)

def Covers : Prop := ∀ x : BVSet.{0,0} C, r ⊓ (x ∈ᴮ X) ≤ ⨆ i, w i ⊓ (x =ᴮ a i)

def Distinct : Prop := ∀ i j, i ≠ j → r ⊓ w i ⊓ w j ⊓ (a i =ᴮ a j) = ⊥

theorem edge_first (ha : Inside w a r X) (x y : BVSet.{0,0} C) :
    r ⊓ edge w a b x y ≤ (x ∈ᴮ X) := by
  rw [edge,inf_iSup_eq]
  apply iSup_le
  intro i
  apply (le_inf _ ((inf_le_inf le_rfl inf_le_left).trans (ha i))).trans
    (mem_congr_left (a i) x X)
  rw [bvEq_symm]
  exact inf_le_right.trans (inf_le_right.trans inf_le_left)

theorem edge_total (hc : Covers w a r X) (x : BVSet.{0,0} C) :
    ∃ y, r ⊓ (x ∈ᴮ X) ≤ edge w a b x y := by
  obtain ⟨y,hy⟩ := exists_maximum_of_extensional _ (graphValue_extensional_right (pairs w a b) x)
  refine ⟨y,?_⟩
  rw [← graphValue_pairs,hy]
  apply (hc x).trans
  refine iSup_le fun i => le_iSup_of_le (b i) ?_
  rw [graphValue_pairs,edge]
  exact le_iSup_of_le i (by rw [bvEq_refl,inf_top_eq])

def Functional : Prop :=
  ∀ i j, r ⊓ w i ⊓ w j ⊓ (a i =ᴮ a j) ≤ (b i =ᴮ b j)

theorem functional_of_distinct (ha : Distinct w a r) : Functional w a b r := by
  intro i j
  by_cases h : i = j
  · subst j
    rw [bvEq_refl (b i)]
    exact le_top
  · exact (ha i j h).le.trans bot_le

theorem edge_unique (ha : Functional w a b r) (x y z : BVSet.{0,0} C) :
    r ⊓ edge w a b x y ⊓ edge w a b x z ≤ (y =ᴮ z) := by
  simp only [edge,inf_iSup_eq,iSup_inf_eq]
  apply iSup_le
  intro j
  apply iSup_le
  intro i
  have hy : r ⊓ (w i ⊓ ((x =ᴮ a i) ⊓ (y =ᴮ b i))) ≤ (y =ᴮ b i) :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  have hz : w j ⊓ ((x =ᴮ a j) ⊓ (z =ᴮ b j)) ≤ (b j =ᴮ z) := by
    rw [bvEq_symm (b j) z]
    exact inf_le_right.trans inf_le_right
  apply (le_inf _ (inf_le_right.trans hz)).trans (bvEq_trans _ _ _)
  apply (le_inf (inf_le_left.trans hy) _).trans (bvEq_trans _ _ _)
  apply le_trans _ (ha i j)
  refine le_inf (inf_le_inf (inf_le_inf le_rfl inf_le_left) inf_le_left) ?_
  exact (inf_le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (inf_le_right.trans inf_le_left)).trans (bvEq_subst_left _ _ _)

variable (J : Order.Ideal C) [J.IsPrime]

theorem quotient_edge (x y : BVSet.{0,0} C) :
    graphAt (quotientName J (pairs w a b)) (quotientName J x) (quotientName J y) ↔
      edge w a b x y ∉ J := by
  rw [graphValue_quotient,graphValue_pairs]

theorem quotient_function (hr : r ∉ J) (ha : Inside w a r X) (hb : Inside w b r Y)
    (hc : Covers w a r X) (hd : Functional w a b r) :
    functionGraph (quotientName J (pairs w a b)) (quotientName J X) (quotientName J Y) := by
  have ha' (x y : BVSet.{0,0} C) (h : edge w a b x y ∉ J) :
      belongs (quotientName J x) (quotientName J X) :=
    (belongs_quotientName J x X).mpr fun h' =>
      accepted_meet J hr h (J.lower (edge_first w a b r X ha x y) h')
  have hb' (x y : BVSet.{0,0} C) (h : edge w a b x y ∉ J) :
      belongs (quotientName J y) (quotientName J Y) := by
    rw [edge_swap] at h
    exact (belongs_quotientName J y Y).mpr fun h' =>
      accepted_meet J hr h (J.lower (edge_first w b a r Y hb y x) h')
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨p,rfl⟩ := quotientName_surjective J p
    obtain ⟨x,y,hxy⟩ := pairs_decompose w a b p
    have heq := (quotientName_eq J _ _).mpr (fun h =>
      (belongs_quotientName J _ _).mp hp (J.lower hxy h))
    rw [heq] at hp ⊢
    have h : edge w a b x y ∉ J := (quotient_edge w a b J _ _).mp
      ⟨_,hp,ordered_quotient J x y⟩
    exact ⟨_,ha' x y h,_,hb' x y h,ordered_quotient J x y⟩
  · intro x hx
    obtain ⟨x,rfl⟩ := quotientName_surjective J x
    obtain ⟨y,hy⟩ := edge_total w a b r X hc x
    have h : edge w a b x y ∉ J := fun h =>
      accepted_meet J hr ((belongs_quotientName J x X).mp hx) (J.lower hy h)
    refine ⟨_,hb' x y h,(quotient_edge w a b J _ _).mpr h,?_⟩
    intro z hz
    obtain ⟨z,rfl⟩ := quotientName_surjective J z
    have hz' := (quotient_edge w a b J _ _).mp hz
    exact (quotientName_eq J _ _).mpr fun h' =>
      accepted_meet J (accepted_meet J hr hz') h (J.lower (edge_unique w a b r hd x z y) h')

theorem quotient_injection (hr : r ∉ J) (ha : Inside w a r X) (hb : Inside w b r Y)
    (hc : Covers w a r X) (hd : Distinct w a r) (he : Distinct w b r) :
    injectiveGraph (quotientName J (pairs w a b)) (quotientName J X) (quotientName J Y) := by
  refine ⟨quotient_function w a b r X Y J hr ha hb hc (functional_of_distinct w a b r hd),?_⟩
  · rintro x y z ⟨hx,hy⟩
    obtain ⟨x,rfl⟩ := quotientName_surjective J x
    obtain ⟨y,rfl⟩ := quotientName_surjective J y
    obtain ⟨z,rfl⟩ := quotientName_surjective J z
    rw [quotient_edge,edge_swap] at hx hy
    exact (quotientName_eq J _ _).mpr fun h =>
      accepted_meet J (accepted_meet J hr hx) hy (J.lower (edge_unique w b a r
        (functional_of_distinct w b a r he) z x y) h)

end Injection
end Michael.Forcing
