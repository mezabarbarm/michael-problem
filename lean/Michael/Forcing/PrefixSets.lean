module

public import Michael.Forcing.CylinderPartitions

/-! Internal prefix neighborhoods as names of subsets of Baire space. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet Michael.First Michael.Internal

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem extensional_congr_on {φ : BVSet.{0,0} C → C} (hφ : Extensional φ)
    {r : C} {x y : BVSet.{0,0} C} (he : r ≤ (x =ᴮ y)) : r ⊓ φ x = r ⊓ φ y := by
  apply le_antisymm
  · exact le_inf inf_le_left ((inf_le_inf he le_rfl).trans (hφ x y))
  · rw [bvEq_symm] at he
    exact le_inf inf_le_left ((inf_le_inf he le_rfl).trans (hφ y x))

theorem prefix_cylinder_real (f g : BVSet.{0,0} C) (n : ℕ) (s : CylinderWord)
    (hs : s.1 ≤ n) (r : C)
    (hf : r ≤ (f ∈ᴮ graphSpace C)) (hg : r ≤ (g ∈ᴮ graphSpace C))
    (hp : r ≤ prefixValue f g (check (n : Ordinal.{0}).toPSet))
    (hc : r ≤ cylinder f s) : r ≤ cylinder g s := by
  obtain ⟨u,hu⟩ := real_graph_on f r hf
  obtain ⟨v,hv⟩ := real_graph_on g r hg
  have hp' : r ≤ prefixValue (graph u.val) g (check (n : Ordinal.{0}).toPSet) :=
    (le_inf hu hp).trans (prefixValue_extensional_left _ _ f _)
  have hp'' : r ≤ prefixValue (graph u.val) (graph v.val) (check (n : Ordinal.{0}).toPSet) :=
    (le_inf hv hp').trans (prefixValue_extensional_right _ _ g _)
  have hc' : r ≤ cylinder (graph u.val) s :=
    (le_inf hu hc).trans (cylinder_extensional s f _)
  have hc'' := (le_inf hp'' hc').trans (prefixValue_cylinder u v n s hs)
  rw [bvEq_symm] at hv
  exact (le_inf hv hc'').trans (cylinder_extensional s _ g)

theorem cylinders_agree_real (f g : BVSet.{0,0} C) (s : CylinderWord) (r : C)
    (hf : r ≤ (f ∈ᴮ graphSpace C)) (hg : r ≤ (g ∈ᴮ graphSpace C))
    (hc : r ≤ cylinder f s) (hd : r ≤ cylinder g s) :
    r ≤ prefixValue f g (check (s.1 : Ordinal.{0}).toPSet) := by
  obtain ⟨u,hu⟩ := real_graph_on f r hf
  obtain ⟨v,hv⟩ := real_graph_on g r hg
  have hc' : r ≤ cylinder (graph u.val) s :=
    (le_inf hu hc).trans (cylinder_extensional s f _)
  have hd' : r ≤ cylinder (graph v.val) s :=
    (le_inf hv hd).trans (cylinder_extensional s g _)
  have hp : r ≤ prefixValue (graph u.val) (graph v.val)
      (check (s.1 : Ordinal.{0}).toPSet) := by
    rw [prefixValue_graph]
    exact (le_inf hc' hd').trans (cylinders_agree u v s.1 s.2)
  rw [bvEq_symm] at hu hv
  have hp' := (le_inf hu hp).trans (prefixValue_extensional_left _ _ _ f)
  exact (le_inf hv hp').trans (prefixValue_extensional_right _ _ _ g)

noncomputable def prefixSet (f m : BVSet.{0,0} C) : BVSet.{0,0} C :=
  separate (graphSpace C) (fun g => prefixValue f g m)

theorem mem_prefixSet (f m g : BVSet.{0,0} C) :
    (g ∈ᴮ prefixSet f m) = (g ∈ᴮ graphSpace C) ⊓ prefixValue f g m :=
  mem_separate _ _ (prefixValue_extensional_right f m)

theorem prefixSet_quotient (J : Order.Ideal C) [J.IsPrime] (f m g : BVSet.{0,0} C) :
    belongs (quotientName J g) (quotientName J (prefixSet f m)) ↔
      belongs (quotientName J g) (quotientName J (graphSpace C)) ∧
        samePrefix (quotientName J f) (quotientName J g) (quotientName J m) := by
  rw [belongs_quotientName,mem_prefixSet,accepted_inf,belongs_quotientName,prefixValue_quotient]

theorem prefixSet_congr_left (f g m : BVSet.{0,0} C) :
    (f =ᴮ g) ≤ (prefixSet f m =ᴮ prefixSet g m) := by
  apply (forces_iff_prime _ _).mpr
  intro J hJ he
  apply (quotientName_eq J _ _).mp
  apply Internal.extensionality
  intro x
  obtain ⟨x,rfl⟩ := quotientName_surjective J x
  rw [prefixSet_quotient,prefixSet_quotient,(quotientName_eq J f g).mpr he]

theorem prefixSet_congr_length (f m n : BVSet.{0,0} C) :
    (m =ᴮ n) ≤ (prefixSet f m =ᴮ prefixSet f n) := by
  apply (forces_iff_prime _ _).mpr
  intro J hJ he
  apply (quotientName_eq J _ _).mp
  apply Internal.extensionality
  intro x
  obtain ⟨x,rfl⟩ := quotientName_surjective J x
  rw [prefixSet_quotient,prefixSet_quotient,(quotientName_eq J m n).mpr he]

theorem prefixSet_cylinder (f : BVSet.{0,0} C) (s : CylinderWord) :
    (f ∈ᴮ graphSpace C) ⊓ cylinder f s ≤
      (prefixSet f (check (s.1 : Ordinal.{0}).toPSet) =ᴮ cylinderName s) := by
  rw [bvEq_eq_iInf_mem_iff]
  apply le_iInf
  intro g
  rw [mem_prefixSet,mem_cylinderName]
  apply le_inf
  · rw [le_himp_iff]
    apply le_inf (inf_le_right.trans inf_le_left)
    apply prefix_cylinder_real f g s.1 s le_rfl
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_right.trans inf_le_left
    · exact inf_le_right.trans inf_le_right
    · exact inf_le_left.trans inf_le_right
  · rw [le_himp_iff]
    apply le_inf (inf_le_right.trans inf_le_left)
    apply cylinders_agree_real f g s
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_right.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right.trans inf_le_right

theorem prefixSet_graph_in_basis (u : DigitName C) (n : ℕ) :
    (prefixSet (graph u.val) (check (n : Ordinal.{0}).toPSet) ∈ᴮ cylinderBasis C) = ⊤ := by
  apply top_unique
  rw [← cylinders_cover u n]
  apply iSup_le
  intro s
  have h := prefixSet_cylinder (graph u.val) ⟨n,s⟩
  rw [graph_mem u,top_inf_eq] at h
  exact h.trans (by
    rw [cylinderBasis,mem_mk]
    exact le_iSup_of_le ⟨n,s⟩ (by rw [top_inf_eq]))

theorem prefixSet_in_basis (f m : BVSet.{0,0} C) :
    (f ∈ᴮ graphSpace C) ⊓ (m ∈ᴮ BVSet.omega) ≤ (prefixSet f m ∈ᴮ cylinderBasis C) := by
  rw [mem_omega_checked,inf_iSup_eq]
  apply iSup_le
  intro n
  let r := (f ∈ᴮ graphSpace C) ⊓ (m =ᴮ check (n : Ordinal.{0}).toPSet)
  obtain ⟨u,hu⟩ := real_graph_on f r inf_le_left
  have hm : r ≤ (prefixSet f m =ᴮ prefixSet f (check (n : Ordinal.{0}).toPSet)) :=
    inf_le_right.trans (prefixSet_congr_length f m _)
  have hf : r ≤ (prefixSet f (check (n : Ordinal.{0}).toPSet) =ᴮ
      prefixSet (graph u.val) (check (n : Ordinal.{0}).toPSet)) :=
    hu.trans (prefixSet_congr_left f _ _)
  have he := (le_inf hm hf).trans (bvEq_trans _ _ _)
  have h := mem_congr_left (prefixSet (graph u.val) (check (n : Ordinal.{0}).toPSet))
    (prefixSet f m) (cylinderBasis C)
  rw [prefixSet_graph_in_basis,inf_top_eq,bvEq_symm] at h
  exact he.trans h

end Michael.Forcing
