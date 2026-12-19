module

public import Michael.Iteration.Quotient
public import Michael.Forcing.Evaluation

/-!
# The whole order as a two-step forcing

The second coordinate is a genuine small Boolean name for a member of
the quotient. A ground condition may be chosen after strengthening the
first coordinate. This yields a dense embedding of the original forcing
into the two-step order, and therefore isomorphic Boolean completions.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet

namespace Michael.Forcing.Projection

open Completion

universe u

variable {P Q : Type u} [Preorder P] [Preorder Q] (π : Projection P Q)

/-- Small names for members of the checked ground carrier. -/
noncomputable abbrev GroundCode (P Q : Type u) [Preorder P] [Preorder Q] :=
  MemberCode (fullCarrier P Q)

/-- The checked graph of the order, read over the prefix completion. -/
noncomputable def relation (P : Type u) [Preorder P]
    (x y : BVSet.{u,u} (Completion Q)) : Completion Q :=
  ordered x y ∈ᴮ check (orderGraph P)

theorem relation_eq (P : Type u) [Preorder P] (x y : BVSet.{u,u} (Completion Q)) :
    relation P x y = ⨆ i : {p : P × P // p.1 ≤ p.2},
      (x =ᴮ check (code i.val.1)) ⊓ (y =ᴮ check (code i.val.2)) := by
  simp only [relation, orderGraph, check_mk, mem_mk, top_inf_eq, check_groundOrdered, bvEq_ordered]

theorem relation_of_le {p q : P} (hpq : p ≤ q) (x y : BVSet.{u,u} (Completion Q)) :
    (x =ᴮ check (code p)) ⊓ (y =ᴮ check (code q)) ≤ relation P x y := by
  rw [relation_eq]
  exact le_iSup_of_le (⟨(p, q), hpq⟩ : {p : P × P // p.1 ≤ p.2}) le_rfl

theorem relation_refl (P : Type u) [Preorder P] (x : BVSet.{u,u} (Completion Q)) :
    (x ∈ᴮ fullCarrier P Q) ≤ relation P x x := by
  simp only [fullCarrier, family, check_mk, mem_mk, top_inf_eq]
  exact iSup_le fun p => (le_inf le_rfl le_rfl).trans
    (relation_of_le (show p.val ≤ p.val from le_rfl) x x)

theorem relation_trans (P : Type u) [Preorder P] (x y z : BVSet.{u,u} (Completion Q)) :
    relation P x y ⊓ relation P y z ≤ relation P x z := by
  rw [relation_eq, relation_eq P y z, iSup_inf_eq]
  apply iSup_le
  rintro ⟨⟨p, q⟩, hpq⟩
  rw [inf_iSup_eq]
  apply iSup_le
  rintro ⟨⟨r, s⟩, hrs⟩
  by_cases h : q = r
  · subst r
    exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)).trans
      (relation_of_le (le_trans (show p ≤ q from hpq) hrs) x z)
  · have hv := bvEq_subst_left y (check (code q)) (check (code r))
    rw [check_bvEq_bot_of_not_equiv (fun he => h (code_injective he))] at hv
    exact (le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_left)).trans (hv.trans bot_le)

theorem relation_check_not_le {p q : P} (hn : ¬ p ≤ q) :
    relation (Q := Q) P (check (code p)) (check (code q)) = ⊥ := by
  rw [relation_eq, iSup_eq_bot]
  rintro ⟨⟨r, s⟩, hrs⟩
  change (check (𝔹 := Completion Q) (code p) =ᴮ check (code r)) ⊓
    (check (code q) =ᴮ check (code s)) = ⊥
  by_cases hp : p = r
  · subst r
    have hq : q ≠ s := fun e => hn (e.symm ▸ (show p ≤ s from hrs))
    rw [check_bvEq_bot_of_not_equiv (fun he => hq (code_injective he)), inf_bot_eq]
  · rw [check_bvEq_bot_of_not_equiv (fun he => hp (code_injective he)), bot_inf_eq]

/-- The forcing with a quotient name at the second coordinate. -/
structure TwoStep where
  first : Q
  second : GroundCode P Q
  valid : Forces (value first) (decode second ∈ᴮ π.fiberName)

instance : Preorder π.TwoStep where
  le x y := x.first ≤ y.first ∧
    Forces (value x.first) (relation P (decode x.second) (decode y.second))
  le_refl x := ⟨le_rfl, (show value x.first ≤ _ from x.valid).trans
    ((π.fiber_subset _).trans (relation_refl P _))⟩
  le_trans x y z h h' := ⟨h.1.trans h'.1,
    (le_inf (show value x.first ≤ _ from h.2) ((value_mono h.1).trans h'.2)).trans
      (relation_trans P _ _ _)⟩

noncomputable def constCode (Q : Type u) [Preorder Q] (p : P) : GroundCode P Q :=
  Classical.choose (code_total (mem_fullCarrier (Y := Q) p))

theorem constCode_eq (Q : Type u) [Preorder Q] (p : P) :
    (decode (constCode Q p) =ᴮ check (code p)) = ⊤ :=
  Classical.choose_spec (code_total (mem_fullCarrier (Y := Q) p))

noncomputable def diagonal (p : P) : π.TwoStep where
  first := π p
  second := constCode Q p
  valid := by
    rw [mem_eq_of_topEq_left (z := π.fiberName) (constCode_eq Q p), mem_fiberName]
    exact le_rfl

theorem diagonal_le_iff {p q : P} : π.diagonal p ≤ π.diagonal q ↔ p ≤ q := by
  constructor
  · intro h
    have hrel : value (π p) ≤ relation P (decode (constCode Q p)) (decode (constCode Q q)) := h.2
    have e : (ordered (decode (constCode Q p)) (decode (constCode Q q)) =ᴮ
        ordered (check (code p)) (check (code q))) = ⊤ := by
      rw [bvEq_ordered, constCode_eq, constCode_eq, inf_top_eq]
    have he := mem_eq_of_topEq_left (z := check (orderGraph P)) e
    by_contra hn
    exact value_ne_bot _ (bot_unique (hrel.trans_eq (he.trans (relation_check_not_le hn))))
  · intro h
    refine ⟨π.mono h, le_trans ?_ (relation_of_le h _ _)⟩
    dsimp only [diagonal]
    rw [constCode_eq, constCode_eq, inf_top_eq]
    exact le_top

/-- Densely, the second name is checked and the first coordinate is
exactly the projection of the chosen stronger condition. -/
theorem diagonal_dense (x : π.TwoStep) : ∃ p, π.diagonal p ≤ x := by
  have h := x.valid
  rw [fiberName, mem_mk] at h
  obtain ⟨q, hq, p, hp⟩ := forces_iSup_iff.mp h x.first le_rfl
  have hle : value q ≤ value (π p) ⊓ (decode x.second =ᴮ check (code p)) := hp
  obtain ⟨r, hrq, hrp⟩ := value_le_value.mp (hle.trans inf_le_left) q le_rfl
  obtain ⟨s, hsp, hs⟩ := π.lift p r hrp
  refine ⟨s, hs.le.trans (hrq.trans hq), ?_⟩
  change value (π s) ≤ relation P (decode (constCode Q s)) (decode x.second)
  apply le_trans _ (relation_of_le hsp _ _)
  rw [constCode_eq, top_inf_eq, hs]
  exact (value_mono hrq).trans (hle.trans inf_le_right)

noncomputable def factor : DenseEmbedding P π.TwoStep where
  map := π.diagonal
  le_iff := π.diagonal_le_iff
  dense := π.diagonal_dense

noncomputable def factorEquiv : Completion π.TwoStep ≃o Completion P :=
  π.factor.equivalence

/-- The quotient name evaluates to the actual set of conditions with
projection in the filter, encoded by the same ground labels. -/
theorem evaluate_fiberName {G : Order.PFilter Q} {sets : Set (Set Q)}
    (hg : External.GenericFor G sets) (ht : ∀ q : Q, External.conditionTest q ∈ sets) :
    PSet.Equiv (External.evaluate G π.fiberName) (family {p : P | π p ∈ G}) := by
  have h (q : Q) := External.accept_value_iff (hg _ (ht q) (External.dense_conditionTest q))
  rw [fiberName, External.evaluate, family, PSet.equiv_iff]
  exact ⟨fun i => ⟨⟨i.val, (h (π i.val)).mp i.property⟩, External.evaluate_check G (code i.val)⟩,
    fun i => ⟨⟨i.val, (h (π i.val)).mpr i.property⟩, External.evaluate_check G (code i.val)⟩⟩

end Michael.Forcing.Projection
