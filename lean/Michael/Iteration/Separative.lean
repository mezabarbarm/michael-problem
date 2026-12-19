module

public import Michael.Iteration.Successors
public import Michael.Iteration.Iterand

/-!
# Separativity of a countable-support iteration of named orders

For a presentation whose comparison table is interpreted by the actual
Boolean completion of each prefix, the local separation lemma supplies a
stronger prefix and a single new coordinate. The old tail can be kept.
-/

@[expose] public section

open Set Michael.Forcing Michael.Forcing.Completion

namespace Michael.Iteration

universe u

variable {ι : Type u} [LinearOrder ι] {S : System.{u,u} ι}

namespace Condition

/-- Change exactly one coordinate, preserving countable support. -/
def replace (p : Condition S) (i : ι) (x : S.C i) : Condition S := by
  refine ⟨Function.update p.coord i x, (p.small.insert i).mono ?_⟩
  intro j hj
  by_cases h : j = i
  · exact Or.inl h
  · exact Or.inr (by simpa only [mem_ofPred_eq, Function.update_of_ne h] using hj)

theorem replace_same (p : Condition S) (i : ι) (x : S.C i) : p.replace i x i = x :=
  Function.update_self ..

theorem replace_ne (p : Condition S) {i j : ι} (h : j ≠ i) (x : S.C i) :
    p.replace i x j = p j := Function.update_of_ne h _ _

theorem project_replace (p : Condition S) (i : ι) (x : S.C i) :
    (p.replace i x).project (Iio i) = p.project (Iio i) := by
  apply Subtype.ext
  change (p.replace i x).cut (Iio i) = p.cut (Iio i)
  ext j
  by_cases h : j ∈ Iio i
  · rw [cut_mem _ h, cut_mem _ h, replace_ne _ (ne_of_lt h)]
  · rw [cut_out _ h, cut_out _ h]

end Condition

/-- Coordinate names, identified with small total codes. The only
comparison assumption is that the given table is precisely the forcing
comparison in the actual prefix completion. -/
structure Presentation (S : System.{u,u} ι) where
  P : ι → Type u
  [order : ∀ i, Preorder (P i)]
  identify : ∀ i, Stage S (Iio i) ≃o P i
  iterand : ∀ i, Iterand (Completion (P i))
  code : ∀ i, S.C i → (iterand i).Coord
  onto : ∀ i, Function.Surjective (code i)
  cmp_iff : ∀ i (p : Condition S) (x y : S.C i),
    S.cmp i (prior p.coord i) x y ↔
      Forces (value (identify i (p.project (Iio i)))) ((iterand i).compare (code i x) (code i y))

attribute [instance] Presentation.order

namespace Presentation

variable (M : Presentation S)

theorem le_at {p q : Condition S} (h : p ≤ q) (i : ι) :
    value (M.identify i (p.project (Iio i))) ≤
      (M.iterand i).compare (M.code i (p i)) (M.code i (q i)) :=
  (M.cmp_iff i p _ _).mp (h i)

/-- Below a condition p, insert a chosen strengthening c over a
stronger prefix u while leaving all later coordinate names unchanged. -/
theorem insert_at (p : Condition S) (i : ι) (u : Stage S (Iio i))
    (hu : u ≤ p.project (Iio i)) (c : (M.iterand i).Coord)
    (hc : value (M.identify i u) ≤ (M.iterand i).compare c (M.code i (p i))) :
    ∃ r ≤ p, r.project (Iio i) = u ∧ M.code i (r i) = c ∧ ∀ j > i, r j = p j := by
  obtain ⟨p', hp', he, ht⟩ := Condition.lift_project (IsLowerSet.Iio i) p u hu
  obtain ⟨x, hx⟩ := M.onto i c
  let r := p'.replace i x
  have hr : r.project (Iio i) = u := (Condition.project_replace ..).trans he
  have hec : M.code i (r i) = c := by rw [show r = _ from rfl, Condition.replace_same, hx]
  refine ⟨r, le_trans ?_ hp', hr, hec, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      apply (M.cmp_iff i r _ _).mpr
      rw [hr, hec, ht i (by simp)]
      exact hc
    · rw [show r j = p' j from Condition.replace_ne _ h _]
      exact S.refl _ _ _
  · intro j hj
    exact (Condition.replace_ne _ (ne_of_gt hj) _).trans (ht _ (not_lt.mpr hj.le))

/-- Total names allow using any failed coordinate. Forced incompatibility
persists after all further strengthenings of its prefix. -/
theorem separative (hs : ∀ i, (M.iterand i).Separative) : Separative (Condition S) := by
  intro p q h
  rw [Condition.le_iff] at h
  obtain ⟨i, hi⟩ := not_forall.mp h
  rw [M.cmp_iff] at hi
  obtain ⟨c, hc⟩ := (M.iterand i).separate (hs i) _ _ hi
  obtain ⟨u, hu, hv⟩ := inf_ne_bot_iff.mp hc
  obtain ⟨u, rfl⟩ := (M.identify i).surjective u
  obtain ⟨r, hr, he, hrc, _⟩ := M.insert_at p i u
    ((M.identify i).le_iff_le.mp hu) c (hv.trans inf_le_left)
  refine ⟨r, hr, ?_⟩
  rintro ⟨t, htr, htq⟩
  have ht : t.project (Iio i) ≤ u := (Condition.project_mono (IsLowerSet.Iio i) htr).trans_eq he
  have hno := (value_mono ((M.identify i).monotone ht)).trans (hv.trans inf_le_right)
  have h1 := M.le_at htr i
  rw [hrc] at h1
  have hyes : value (M.identify i (t.project (Iio i))) ≤ (M.iterand i).common c (M.code i (q i)) :=
    le_iSup_of_le (M.code i (t i)) (le_inf h1 (M.le_at htq i))
  exact value_ne_bot _ (bot_unique ((le_inf hyes hno).trans_eq inf_compl_eq_bot))

theorem mem_successors (hs : ∀ i, (M.iterand i).Separative)
    {G : Order.PFilter (Condition S)} {sets : Set (Set (Condition S))}
    (hg : External.GenericFor G sets) {p : Condition S} (hp : successorTest p ∈ sets) :
    p ∈ G ↔ ∀ i ∈ p.support,
      p.project (Iic i) ∈ (projection S (IsLowerSet.Iic i)).push G :=
  generic_mem_iff_successors (M.separative hs) hg hp

end Presentation

end Michael.Iteration
