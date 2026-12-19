module

public import Michael.Iteration.Twins

/-!
# Countable hulls for the coordinate decision tests

Closure under a fixed family of Skolem operations and under all the
decision tests is obtained simultaneously. A distinguished condition
can always be placed in the first position of the enumeration.
-/

@[expose] public section

open Set BooleanValued BooleanValued.BVSet
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Iteration.Labels

variable {ι : Type} [LinearOrder ι] {S : System ι} {R : Presentation S} {L : Type}

/-- A name contained in a checked ground family supplies the required
coordinate labels. The family may have repetitions. -/
noncomputable def of_checked (g : ∀ _ : ι, L → PSet.{0})
    (h : ∀ i, subsetValue (R.iterand i).carrier (check (PSet.mk L (g i))) = ⊤) :
    Labels R L where
  name i b := check (g i b)
  total i x := by
    have he := h i
    rw [subsetValue_eq_iInf_mem] at he
    have hm := le_iInf_iff.mp he.ge (decode (R.code i x))
    rw [le_himp_iff,top_inf_eq,
      show (decode (R.code i x) ∈ᴮ (R.iterand i).carrier) = ⊤ from (R.code i x).property]
      at hm
    simpa only [check_mk,mem_mk,top_inf_eq] using top_unique hm

variable (A : Labels R L)

def tests (M : Set (Condition S)) : Set (Set (Condition S)) :=
  ⋃ p ∈ M, (fun i => A.test i p) '' p.support

theorem tests_countable {M : Set (Condition S)} (hm : M.Countable) :
    (A.tests M).Countable :=
  hm.biUnion fun p _ => p.countable_support.image _

theorem tests_mono : Monotone A.tests := by
  intro M N h D hd
  obtain ⟨p,hp,hD⟩ := mem_iUnion₂.mp hd
  exact mem_iUnion₂.mpr ⟨p,h hp,hD⟩

theorem hull (F : SkolemOps (Condition S)) (p : Condition S)
    {E : Set (Set (Condition S))} (he : E.Countable) :
    ∃ M : Set (Condition S), p ∈ M ∧ M.Countable ∧ SkolemClosed F M (E ∪ A.tests M) := by
  let K : ℕ → Set (Condition S) :=
    Nat.rec {p} (fun _ M => skolemStep F M (E ∪ A.tests M))
  have hinc : Monotone K := monotone_nat_of_le_succ fun _ => subset_union_left
  have hc (n : ℕ) : (K n).Countable := by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact skolemStep_countable F ih (he.union (A.tests_countable ih))
  let H := fun n => E ∪ A.tests (K n)
  have hmono : Monotone H := fun _ _ h => union_subset_union (Subset.refl _) (A.tests_mono (hinc h))
  have hsub : E ∪ A.tests (⋃ n, K n) ⊆ ⋃ n, H n := by
    rintro D (hD|hD)
    · exact mem_iUnion.mpr ⟨0,Or.inl hD⟩
    · obtain ⟨q,hq,hq'⟩ := mem_iUnion₂.mp hD
      obtain ⟨n,hn⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨n,Or.inr (mem_iUnion₂.mpr ⟨q,hn,hq'⟩)⟩
  refine ⟨⋃ n, K n, mem_iUnion.mpr ⟨0,rfl⟩,countable_iUnion hc,?_⟩
  intro n l d hl hd
  obtain ⟨i,hi⟩ := finite_parameters hinc l hl
  obtain ⟨j,hj⟩ := finite_parameters hmono d (fun D hD => hsub (hd D hD))
  exact mem_iUnion.mpr ⟨max i j + 1, skolemStep_mem F n l d
    (fun x h => hinc (le_max_left _ _) (hi x h))
    (fun x h => hmono (le_max_right _ _) (hj x h))⟩

def Covered (q : Condition S) (p : ℕ → Condition S) : Prop :=
  ∀ n i, i ∈ (p n).support → PredenseBelow q (A.test i (p n) ∩ range p)

/-- The master and all of its required decision tests. Extra countably
many dense sets may be included for reading a distinguished name. -/
theorem master_hull (hp : Proper (Condition S)) (p : Condition S)
    {E : Set (Set (Condition S))} (he : E.Countable) :
    ∃ q ≤ p, ∃ f : ℕ → Condition S, f 0 = p ∧ A.Covered q f ∧ Master (range f) E q := by
  obtain ⟨F,hF⟩ := hp
  obtain ⟨M,hpM,hc,hclosed⟩ := A.hull F p he
  obtain ⟨q,hq,hm⟩ := hF M _ hc (he.union (A.tests_countable hc)) hclosed p hpM
  obtain ⟨g,hg⟩ := hc.exists_eq_range ⟨p,hpM⟩
  let f : ℕ → Condition S := fun n => Nat.casesOn (motive := fun _ => Condition S) n p g
  have hfm : range f = M := by
    apply Subset.antisymm
    · rintro _ ⟨n,rfl⟩
      cases n with
      | zero => exact hpM
      | succ n => exact hg.symm ▸ (mem_range_self n : g n ∈ range g)
    · intro x hx
      obtain ⟨n,rfl⟩ := show x ∈ range g by rwa [← hg]
      exact ⟨n+1,rfl⟩
  refine ⟨q,hq,f,rfl,?_,?_⟩
  · intro n i hi
    rw [hfm]
    exact hm _ (Or.inr (mem_iUnion₂.mpr ⟨f n,by rw [← hfm]; exact mem_range_self n,
      i,hi,rfl⟩)) (A.dense_test i (f n))
  · rw [hfm]
    exact fun D hD => hm D (Or.inl hD)

end Michael.Iteration.Labels
