module

public import Michael.Forcing.FilterName
public import Michael.Forcing.Pairs

/-!
# The filter and the order graph in the quotient model

The checked relation is an actual set of Kuratowski pairs in the
membership structure. All elements of its carrier, including mixed names,
are covered by the preorder and filter laws below. The final meeting
clause is indexed by ground dense sets, with witnesses in the quotient.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory

namespace Michael.Internal

variable {M : Type*} [language.Structure M]

def preorderOn (A R : M) : Prop :=
  (∀ x, belongs x A → graphAt R x x) ∧
  (∀ x y, graphAt R x y → belongs x A ∧ belongs y A) ∧
  (∀ x y z, graphAt R x y → graphAt R y z → graphAt R x z)

def filterOn (A R G : M) : Prop :=
  isSubset G A ∧ (∃ x, belongs x G) ∧
  (∀ x y, belongs x G → graphAt R x y → belongs y G) ∧
  (∀ x y, belongs x G → belongs y G →
    ∃ z, belongs z G ∧ graphAt R z x ∧ graphAt R z y)

end Michael.Internal

namespace Michael.Forcing.Completion

open Michael.Internal

universe u

variable {P : Type u} [Preorder P]

/-- The actual pre-set of ground pairs coding the preorder. -/
noncomputable def orderGraph (P : Type u) [Preorder P] : PSet.{u} :=
  PSet.mk {p : P × P // p.1 ≤ p.2} fun i =>
    groundOrdered (code i.val.1) (code i.val.2)

theorem mem_orderGraph (x y : BVSet.{u,u} (Completion P)) :
    (ordered x y ∈ᴮ check (orderGraph P)) = below x y := by
  rw [orderGraph, check_mk, mem_mk]
  simp only [check_groundOrdered, top_inf_eq, bvEq_ordered, below]

theorem below_refl (x : BVSet.{u,u} (Completion P)) :
    (x ∈ᴮ check (family (Set.univ : Set P))) ≤ below x x := by
  simp only [family, check_mk, mem_mk, top_inf_eq]
  apply iSup_le
  intro p
  apply le_iSup_of_le (⟨(p.val, p.val), le_rfl⟩ : {p : P × P // p.1 ≤ p.2})
  exact le_inf le_rfl le_rfl

theorem below_domain (x y : BVSet.{u,u} (Completion P)) :
    below x y ≤ (x ∈ᴮ check (family (Set.univ : Set P))) ⊓
      (y ∈ᴮ check (family (Set.univ : Set P))) := by
  simp only [below, family, check_mk, mem_mk, top_inf_eq]
  refine iSup_le fun i => le_inf ?_ ?_
  · exact le_iSup_of_le (⟨i.val.1, Set.mem_univ _⟩ : (Set.univ : Set P)) inf_le_left
  · exact le_iSup_of_le (⟨i.val.2, Set.mem_univ _⟩ : (Set.univ : Set P)) inf_le_right

theorem below_trans (x y z : BVSet.{u,u} (Completion P)) :
    below x y ⊓ below y z ≤ below x z := by
  unfold below
  rw [iSup_inf_eq]
  apply iSup_le
  rintro ⟨⟨p, q⟩, hpq⟩
  rw [inf_iSup_eq]
  apply iSup_le
  rintro ⟨⟨r, s⟩, hrs⟩
  by_cases h : q = r
  · subst r
    apply le_iSup_of_le (⟨(p, s), le_trans (show p ≤ q from hpq) hrs⟩ :
      {p : P × P // p.1 ≤ p.2})
    exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  · have hv := bvEq_subst_left y (check (code q)) (check (code r))
    rw [check_bvEq_bot_of_not_equiv (fun he => h (code_injective he))] at hv
    exact (le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_left)).trans (hv.trans bot_le)

variable (I : Order.Ideal (Completion P)) [hi : I.IsPrime]

theorem graphAt_orderGraph (x y : BVSet.{u,u} (Completion P)) :
    graphAt (ground I (orderGraph P)) (quotientName I x) (quotientName I y) ↔
      below x y ∉ I := by
  rw [graphAt_iff (ordered_quotient I x y), ground, belongs_quotientName, mem_orderGraph]

theorem preorderOn_ground :
    preorderOn (ground I (family (Set.univ : Set P))) (ground I (orderGraph P)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := quotientName_surjective I x
    exact (graphAt_orderGraph I x x).mpr fun h => hx (I.lower (below_refl x) h)
  · intro x y h
    obtain ⟨x, rfl⟩ := quotientName_surjective I x
    obtain ⟨y, rfl⟩ := quotientName_surjective I y
    exact (accepted_inf I).mp fun h' =>
      (graphAt_orderGraph I x y).mp h (I.lower (below_domain x y) h')
  · intro x y z hxy hyz
    obtain ⟨x, rfl⟩ := quotientName_surjective I x
    obtain ⟨y, rfl⟩ := quotientName_surjective I y
    obtain ⟨z, rfl⟩ := quotientName_surjective I z
    exact (graphAt_orderGraph I x z).mpr fun h =>
      accepted_meet I ((graphAt_orderGraph I x y).mp hxy) ((graphAt_orderGraph I y z).mp hyz)
        (I.lower (below_trans x y z) h)

theorem filterOn_generic :
    filterOn (ground I (family (Set.univ : Set P))) (ground I (orderGraph P))
      (quotientName I (generic P)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := quotientName_surjective I x
    exact fun h => hx (I.lower (generic_subset x) h)
  · obtain ⟨x, _, hx⟩ := quotient_meets_dense I (D := Set.univ)
      (fun p => ⟨p, Set.mem_univ _, le_rfl⟩)
    exact ⟨x, hx⟩
  · intro x y hx hxy
    obtain ⟨x, rfl⟩ := quotientName_surjective I x
    obtain ⟨y, rfl⟩ := quotientName_surjective I y
    exact fun h => accepted_meet I ((belongs_quotientName I _ _).mp hx)
      ((graphAt_orderGraph I x y).mp hxy) (I.lower (generic_upward_names x y) h)
  · intro x y hx hy
    obtain ⟨x, rfl⟩ := quotientName_surjective I x
    obtain ⟨y, rfl⟩ := quotientName_surjective I y
    obtain ⟨z, hz⟩ := generic_directed x y
    have h := (accepted_inf I).mp (fun h =>
      accepted_meet I ((belongs_quotientName I _ _).mp hx) ((belongs_quotientName I _ _).mp hy)
        (I.lower hz h))
    obtain ⟨hzx, hzy⟩ := (accepted_inf I).mp h.2
    exact ⟨quotientName I z, h.1, (graphAt_orderGraph I z x).mpr hzx,
      (graphAt_orderGraph I z y).mpr hzy⟩

/-- For ground conditions membership agrees with acceptance of the
corresponding Boolean value. Internal witnesses need not be of this form. -/
theorem ground_mem_generic_iff (p : P) :
    belongs (ground I (code p)) (quotientName I (generic P)) ↔ value p ∉ I := by
  rw [ground, belongs_quotientName, check_mem_generic]

theorem internal_generic :
    preorderOn (ground I (family (Set.univ : Set P))) (ground I (orderGraph P)) ∧
    filterOn (ground I (family (Set.univ : Set P))) (ground I (orderGraph P))
      (quotientName I (generic P)) ∧
    ∀ D : Set P, (∀ p, ∃ d ∈ D, d ≤ p) →
      ∃ x : QuotModel I, belongs x (ground I (family D)) ∧
        belongs x (quotientName I (generic P)) :=
  ⟨preorderOn_ground I, filterOn_generic I, fun _ h => quotient_meets_dense I h⟩

end Michael.Forcing.Completion
