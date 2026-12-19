module

public import Michael.Iteration.Projection
public import Michael.Forcing.Projection

/-!
# Successor cuts and membership in projected filters

The support identity is proved in two forms. The Boolean identity uses
separativity, and the external version requires the filter to meet the
explicit dense set detecting a failed successor cut.
-/

@[expose] public section

open Set Order Michael.Forcing Michael.Forcing.Completion

namespace Michael.Iteration

universe u v

variable {ι : Type u} [LinearOrder ι] {S : System.{u,v} ι} {I J : Set ι}

/-- Projection from the full iteration to a stage. -/
noncomputable def projection (S : System.{u,v} ι) (hj : IsLowerSet J) :
    Projection (Condition S) (Stage S J) where
  map p := p.project J
  mono := Condition.project_mono hj
  onto := Condition.project_surjective _ _
  lift p q h := by
    obtain ⟨r, hr, he, _⟩ := Condition.lift_project hj p q h
    exact ⟨r, hr, he⟩

/-- Projection between stages. -/
noncomputable def restriction (S : System.{u,v} ι) (hi : IsLowerSet I) (h : I ⊆ J) :
    Projection (Stage S J) (Stage S I) where
  map := Stage.restrict I
  mono := Stage.restrict_mono hi
  onto := Stage.restrict_surjective h
  lift p q hq := by
    obtain ⟨r, hr, he, _⟩ := Stage.lift_restrict hi h p q hq
    exact ⟨r, hr, he⟩

theorem embedding_value (hj : IsLowerSet J) (q : Stage S J) :
    (projection S hj).embedding (value q) = value q.val := by
  apply Projection.completion_ext
  intro p
  change Forces _ _ ↔ _
  rw [Projection.forces_embedding_iff]
  change value (p.project J) ≤ value q ↔ _
  rw [value_le_value, value_le_value]
  constructor
  · intro h r hr
    exact (Condition.compatible_project_iff hj r q).mp (h _ (Condition.project_mono hj hr))
  · intro h s hs
    obtain ⟨r, hr, he, _⟩ := Condition.lift_project hj p s hs
    exact he ▸ (Condition.compatible_project_iff hj r q).mpr (h r hr)

theorem embedding_coherent (hi : IsLowerSet I) (hj : IsLowerSet J) (h : I ⊆ J)
    (a : Completion (Stage S I)) :
    (projection S hj).embedding ((restriction S hi h).embedding a) =
      (projection S hi).embedding a := by
  apply Projection.completion_ext
  intro p
  change Forces _ _ ↔ Forces _ _
  rw [Projection.forces_embedding_iff, Projection.forces_embedding_iff,
    Projection.forces_embedding_iff]
  change Forces (value ((p.project J).val.project I)) a ↔ Forces (value (p.project I)) a
  rw [Condition.project_project _ h]

theorem mem_projection_iff (hj : IsLowerSet J) {G : PFilter (Condition S)} {q : Stage S J} :
    q ∈ (projection S hj).push G ↔ q.val ∈ G := by
  rw [Projection.mem_push]
  constructor
  · rintro ⟨p, hp, h⟩
    exact PFilter.mem_of_le ((Condition.project_le_iff hj).mp h) hp
  · exact fun h => ⟨q.val, h, (Condition.project_id q).le⟩

/-- Separativity for a preorder, allowing equivalent representatives. -/
def Separative (P : Type*) [Preorder P] : Prop :=
  ∀ p q : P, ¬ p ≤ q → ∃ r ≤ p, ¬ Compatible r q

theorem Separative.value_le {P : Type*} [Preorder P] (hs : Separative P) {p q : P} :
    value p ≤ value q ↔ p ≤ q := by
  refine ⟨fun h => ?_, fun h => value_mono h⟩
  by_contra hn
  obtain ⟨r, hr, hc⟩ := hs p q hn
  exact hc (value_le_value.mp h r hr)

/-- Boolean counterpart of (A.1), using only the support of p. -/
theorem value_eq_successors (hs : Separative (Condition S)) (p : Condition S) :
    value p = ⨅ i : p.support,
      (projection S (IsLowerSet.Iic i.val)).embedding (value (p.project (Iic i.val))) := by
  apply Projection.completion_ext
  intro q
  rw [hs.value_le, Condition.le_iff_successors, le_iInf_iff]
  simp only [embedding_value, hs.value_le, ← Condition.project_le_iff (IsLowerSet.Iic _)]
  exact ⟨fun h i => h i.val i.property, fun h i hi => h ⟨i, hi⟩⟩

def successorTest (p : Condition S) : Set (Condition S) :=
  {q | q ≤ p ∨ ∃ i ∈ p.support, ¬ Compatible q (p.cut (Iic i))}

theorem dense_successorTest (hs : Separative (Condition S)) (p : Condition S) :
    External.Dense (successorTest p) := by
  intro q
  by_cases h : q ≤ p
  · exact ⟨q, Or.inl h, le_rfl⟩
  rw [Condition.le_iff_successors] at h
  push Not at h
  obtain ⟨i, hi, hne⟩ := h
  obtain ⟨r, hr, hc⟩ := hs q (p.cut (Iic i)) (fun he =>
    hne ((Condition.project_le_iff (IsLowerSet.Iic i)).mpr he))
  exact ⟨r, Or.inr ⟨i, hi, hc⟩, hr⟩

theorem mem_iff_successors {G : PFilter (Condition S)} {p : Condition S}
    (hm : External.Meets G (successorTest p)) :
    p ∈ G ↔ ∀ i ∈ p.support,
      p.project (Iic i) ∈ (projection S (IsLowerSet.Iic i)).push G := by
  constructor
  · intro hp i _
    exact (mem_projection_iff _).mpr (PFilter.mem_of_le (p.le_cut _) hp)
  · intro h
    obtain ⟨q, hq, hg⟩ := hm
    rcases hq with hq | ⟨i, hi, hc⟩
    · exact PFilter.mem_of_le hq hg
    obtain ⟨r, _, hrq, hrp⟩ := G.directed q hg _ ((mem_projection_iff _).mp (h i hi))
    exact (hc ⟨r, hrq, hrp⟩).elim

/-- (A.1) for a specified ground family containing the deciding dense set. -/
theorem generic_mem_iff_successors (hs : Separative (Condition S))
    {G : PFilter (Condition S)} {sets : Set (Set (Condition S))}
    (hg : External.GenericFor G sets) {p : Condition S} (hp : successorTest p ∈ sets) :
    p ∈ G ↔ ∀ i ∈ p.support,
      p.project (Iic i) ∈ (projection S (IsLowerSet.Iic i)).push G :=
  mem_iff_successors (hg _ hp (dense_successorTest hs p))

end Michael.Iteration
