module

public import Michael.Forcing.Generic

/-!
# Filter laws for the canonical generic name

The order on arbitrary (possibly mixed) names is the Boolean extension of
the ground order. Directedness uses a single name as a common strengthening.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet

namespace Michael.Forcing.Completion

universe u

variable {P : Type u} [Preorder P]

theorem inf_value_eq_sSup (p q : P) :
    value p ⊓ value q = sSup (value '' {r : P | r ≤ p ∧ r ≤ q}) := by
  apply le_antisymm
  · have e : value p ⊓ value q =
        Heyting.Regular.toRegular (LowerSet.Iic p ⊓ LowerSet.Iic q) :=
      Heyting.Regular.coe_injective (compl_compl_inf_distrib _ _).symm
    rw [e, Heyting.Regular.gi.gc _ _]
    intro r hr
    exact value_le_iff_mem.mp (le_sSup (Set.mem_image_of_mem value hr))
  · apply sSup_le
    rintro _ ⟨r, hr, rfl⟩
    exact le_inf (value_mono hr.1) (value_mono hr.2)

/-- The ground relation extended to names by Boolean equality. -/
noncomputable def below (x y : BVSet.{u,u} (Completion P)) : Completion P :=
  ⨆ i : {p : P × P // p.1 ≤ p.2},
    (x =ᴮ check (code i.val.1)) ⊓ (y =ᴮ check (code i.val.2))

theorem below_of_le {p q : P} (h : p ≤ q) (x : BVSet.{u,u} (Completion P)) :
    (x =ᴮ check (code q)) ≤ below (check (code p)) x := by
  apply le_iSup_of_le (⟨(p, q), h⟩ : {p : P × P // p.1 ≤ p.2})
  change _ ≤ (_ =ᴮ check (code p)) ⊓ _
  rw [bvEq_refl, top_inf_eq]

theorem below_extensional (y : BVSet.{u,u} (Completion P)) :
    Extensional fun x => below x y := by
  intro x z
  unfold below
  rw [inf_iSup_eq]
  apply iSup_le
  intro i
  apply le_iSup_of_le i
  exact le_inf
    ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (bvEq_subst_left x z _))
    (inf_le_right.trans inf_le_right)

/-- Upward closure holds for all names, not only ground representatives. -/
theorem generic_upward_names (x y : BVSet.{u,u} (Completion P)) :
    (x ∈ᴮ generic P) ⊓ below x y ≤ (y ∈ᴮ generic P) := by
  unfold below
  rw [inf_iSup_eq]
  apply iSup_le
  rintro ⟨⟨p, q⟩, h⟩
  apply le_trans _ (mem_congr_left (check (code q)) y (generic P))
  apply le_inf
  · rw [bvEq_symm (check (code q)) y]
    exact inf_le_right.trans inf_le_right
  · exact (le_inf (inf_le_right.trans inf_le_left) inf_le_left).trans
      ((mem_congr_left x (check (code p)) (generic P)).trans (generic_upward h))

/-- A single name is a common strengthening on the whole region where
both inputs belong to the canonical generic. -/
theorem generic_directed (x y : BVSet.{u,u} (Completion P)) :
    ∃ z, (x ∈ᴮ generic P) ⊓ (y ∈ᴮ generic P) ≤
      (z ∈ᴮ generic P) ⊓ (below z x ⊓ below z y) := by
  let φ := fun z => (z ∈ᴮ generic P) ⊓ (below z x ⊓ below z y)
  have hext : Extensional φ := by
    intro r s
    exact le_inf
      ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
        (mem_congr_left r s (generic P)))
      (le_inf
        ((le_inf inf_le_left ((inf_le_right.trans inf_le_right).trans inf_le_left)).trans
          (below_extensional x r s))
        ((le_inf inf_le_left ((inf_le_right.trans inf_le_right).trans inf_le_right)).trans
          (below_extensional y r s)))
  obtain ⟨z, hz⟩ := exists_maximum_of_extensional φ hext
  refine ⟨z, le_trans ?_ hz.ge⟩
  rw [generic, mem_mk, mem_mk, iSup_inf_eq]
  apply iSup_le
  intro p
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  rw [inf_inf_inf_comm, inf_value_eq_sSup, sSup_image', iSup_inf_eq]
  apply iSup_le
  rintro ⟨r, hr⟩
  apply le_iSup_of_le (check (code r))
  unfold φ
  rw [check_mem_generic]
  exact le_inf inf_le_left (le_inf
    ((inf_le_right.trans inf_le_left).trans (below_of_le hr.1 x))
    ((inf_le_right.trans inf_le_right).trans (below_of_le hr.2 y)))

end Michael.Forcing.Completion
