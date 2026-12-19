module

public import Michael.Iteration.Defs

/-!
# Complete projections and coherence of countable-support conditions

Stages are initial segments of a single system. A stronger prefix can
replace the old prefix without changing any tail coordinate. At a limit,
the order is detected on the successor cuts of the weaker condition.
-/

@[expose] public section

open Set Michael.Forcing

namespace Michael.Iteration

universe u v

variable {ι : Type u} [LinearOrder ι] {S : System.{u,v} ι} {I J K : Set ι}

/-- A stage is represented by padding all later coordinates with top. -/
abbrev Stage (S : System.{u,v} ι) (J : Set ι) := {p : Condition S // p.support ⊆ J}

namespace Condition

noncomputable def project (p : Condition S) (J : Set ι) : Stage S J :=
  ⟨p.cut J, by rw [support_cut]; exact inter_subset_right⟩

theorem project_mono (hj : IsLowerSet J) : Monotone (fun p : Condition S => p.project J) :=
  fun _ _ h => cut_mono hj h

theorem project_id (p : Stage S J) : p.val.project J = p :=
  Subtype.ext (cut_eq_self p.property)

theorem project_surjective (S : System.{u,v} ι) (J : Set ι) :
    Function.Surjective (fun p : Condition S => p.project J) :=
  fun p => ⟨p.val, project_id p⟩

theorem project_project (p : Condition S) (h : I ⊆ J) :
    (p.project J).val.project I = p.project I := Subtype.ext (cut_cut p h)

theorem project_le_iff (hj : IsLowerSet J) {p : Condition S} {q : Stage S J} :
    p.project J ≤ q ↔ p ≤ q.val := by
  constructor
  · exact fun h => (le_cut p J).trans h
  · intro h
    have he : p.project J ≤ q.val.project J := project_mono hj h
    rwa [project_id] at he

theorem lift_project (hj : IsLowerSet J) (p : Condition S) (q : Stage S J)
    (h : q ≤ p.project J) : ∃ r ≤ p, r.project J = q ∧ ∀ i ∉ J, r i = p i := by
  refine ⟨p.splice q.val J, splice_le hj h, Subtype.ext ?_, fun _ hi => splice_out _ _ hi⟩
  exact (splice_cut _ _ _).trans (cut_eq_self q.property)

theorem compatible_project_iff (hj : IsLowerSet J) (p : Condition S) (q : Stage S J) :
    Completion.Compatible (p.project J) q ↔ Completion.Compatible p q.val := by
  constructor
  · rintro ⟨s, hs, hsq⟩
    obtain ⟨r, hr, hproj, _⟩ := lift_project hj p s hs
    exact ⟨r, hr, (project_le_iff hj).mp (hproj.symm ▸ hsq)⟩
  · rintro ⟨r, hr, hq⟩
    exact ⟨r.project J, project_mono hj hr, (project_le_iff hj).mpr hq⟩

theorem dense_project_preimage (hj : IsLowerSet J) {D : Set (Stage S J)}
    (hD : ∀ p, ∃ d ∈ D, d ≤ p) : ∀ p : Condition S, ∃ r ≤ p, r.project J ∈ D := by
  intro p
  obtain ⟨q, hq, hpq⟩ := hD (p.project J)
  obtain ⟨r, hr, he, _⟩ := lift_project hj p q hpq
  exact ⟨r, hr, he.symm ▸ hq⟩

/-- A.1 at the order level. Only the support of p has to be checked. -/
theorem le_iff_successors {q p : Condition S} :
    q ≤ p ↔ ∀ i ∈ p.support, q.project (Iic i) ≤ p.project (Iic i) := by
  constructor
  · exact fun h i _ => project_mono (IsLowerSet.Iic i) h
  · intro h i
    by_cases hi : i ∈ p.support
    · have hc : q.cut (Iic i) ≤ p.cut (Iic i) := h i hi
      have he := hc i
      rwa [prefix_cut _ (IsLowerSet.Iic i) self_mem_Iic,
        cut_mem _ self_mem_Iic, cut_mem _ self_mem_Iic] at he
    · rw [outside hi]
      exact S.top _ _ _

end Condition

namespace Stage

/-- Restriction between two stages. The data J and I are kept explicit,
so composition can be stated with literal equality. -/
noncomputable def restrict (I : Set ι) (p : Stage S J) : Stage S I := p.val.project I

theorem restrict_mono (hi : IsLowerSet I) : Monotone (restrict (S := S) (J := J) I) :=
  fun _ _ h => Condition.project_mono hi h

theorem restrict_restrict (h : I ⊆ J) (p : Stage S K) :
    restrict I (restrict J p) = restrict I p := Condition.project_project p.val h

theorem restrict_surjective (h : I ⊆ J) :
    Function.Surjective (restrict (S := S) (J := J) I) :=
  fun p => ⟨⟨p.val, p.property.trans h⟩, Condition.project_id p⟩

theorem lift_restrict (hi : IsLowerSet I) (h : I ⊆ J) (p : Stage S J) (q : Stage S I)
    (hq : q ≤ restrict I p) :
    ∃ r ≤ p, restrict I r = q ∧ ∀ i ∉ I, r.val i = p.val i := by
  obtain ⟨r, hr, he, ht⟩ := Condition.lift_project hi p.val q hq
  have hs : r.support ⊆ J := by
    intro i hir
    by_cases h' : i ∈ I
    · exact h h'
    · exact p.property (fun hi' => hir ((ht i h').trans hi'))
  exact ⟨⟨r, hs⟩, hr, he, ht⟩

end Stage

end Michael.Iteration
