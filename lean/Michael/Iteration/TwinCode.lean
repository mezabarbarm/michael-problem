module

public import Michael.Iteration.TwinHull
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Counting the diagrams used for twins

A row records a support coordinate and the labels decided there by
each member of the selected countable set. Empty slots are permitted.
No cardinality estimate on all names or on the iteration itself is used.
-/

@[expose] public section

open Set Cardinal
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Iteration

theorem mk_sequences {X : Type} (h : #X ≤ 𝔠) : #(ℕ → X) ≤ 𝔠 := by
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

theorem mk_optional {X : Type} (h : #X ≤ 𝔠) : #(Option X) ≤ 𝔠 := by
  rw [mk_option]
  exact (add_le_add h le_rfl).trans_eq (continuum_add_nat 1)

theorem mk_product {X Y : Type} (hx : #X ≤ 𝔠) (hy : #Y ≤ 𝔠) : #(X × Y) ≤ 𝔠 := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' hx hy).trans_eq continuum_mul_self

namespace Labels

variable {ι : Type} [LinearOrder ι] {S : System ι} {R : Presentation S} {L : Type}

abbrev Diagram (L : Type) (J : Set ι) := ℕ → ℕ → Option (J × (ℕ → Option L))

omit [LinearOrder ι] in
theorem mk_diagram {J : Set ι} (hL : #L ≤ 𝔠) (hJ : #J ≤ 𝔠) : #(Diagram L J) ≤ 𝔠 :=
  mk_sequences (mk_sequences (mk_optional (mk_product hJ (mk_sequences (mk_optional hL)))))

variable (A : Labels R L)

open scoped Classical in
noncomputable def record (i : ι) (p d : Condition S) : Option L :=
  if h : d ∈ A.test i p then some (Classical.choose h) else none

theorem record_spec {i : ι} {p d : Condition S} {b : L} (h : A.record i p d = some b) :
    A.Decides i p d b := by
  unfold record at h
  split at h
  · rename_i ht
    rw [← Option.some.inj h]
    exact Classical.choose_spec ht
  · contradiction

def row (J : Set ι) (p : ℕ → Condition S) (n : ℕ) : Set (Option (J × (ℕ → Option L))) :=
  insert none {x | ∃ i : J, i.val ∈ (p n).support ∧
    x = some (i,fun k => A.record i.val (p n) (p k))}

theorem enum_row (J : Set ι) (p : ℕ → Condition S) (n : ℕ) :
    ∃ f : ℕ → Option (J × (ℕ → Option L)), A.row J p n = range f := by
  have hc : {i : J | i.val ∈ (p n).support}.Countable :=
    (p n).countable_support.preimage Subtype.val_injective
  have hr : (A.row J p n).Countable := by
    apply Set.Countable.insert
    exact (hc.image (fun i => some (i, fun k => A.record i.val (p n) (p k)))).mono
      fun x h => by obtain ⟨i,hi,rfl⟩ := h; exact ⟨i,hi,rfl⟩
  exact hr.exists_eq_range ⟨none,Or.inl rfl⟩

noncomputable def diagram (J : Set ι) (p : ℕ → Condition S) : Diagram L J :=
  fun n => (A.enum_row J p n).choose

theorem row_of_eq {J : Set ι} {p p' : ℕ → Condition S}
    (he : A.diagram J p = A.diagram J p') (n : ℕ) :
    A.row J p n = A.row J p' n := by
  rw [(A.enum_row J p n).choose_spec, (A.enum_row J p' n).choose_spec]
  exact congrArg range (congrFun he n)

theorem record_of_eq {J : Set ι} {p p' : ℕ → Condition S}
    (he : A.diagram J p = A.diagram J p') (n : ℕ) (i : ι)
    (hi : i ∈ (p n).support ∩ J) :
    i ∈ (p' n).support ∩ J ∧ ∀ k, A.record i (p n) (p k) = A.record i (p' n) (p' k) := by
  let j : J := ⟨i,hi.2⟩
  have hm : some (j, fun k => A.record j.val (p n) (p k)) ∈ A.row J p' n := by
    rw [← A.row_of_eq he n]
    exact Or.inr ⟨j,hi.1,rfl⟩
  rcases hm with he' | ⟨l,hl,h⟩
  · contradiction
  obtain ⟨rfl,hrec⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨⟨hl,hi.2⟩,fun k => congrFun hrec k⟩

theorem twins_of_eq {J : Set ι} {p p' : ℕ → Condition S}
    (he : A.diagram J p = A.diagram J p') : A.Twins J p p' := by
  constructor
  · intro n
    exact Subset.antisymm (fun i hi => (A.record_of_eq he n i hi).1)
      fun i hi => (A.record_of_eq he.symm n i hi).1
  · intro n i hi k ht
    have h := (A.record_of_eq he n i hi).2 k
    refine ⟨Classical.choose ht, Classical.choose_spec ht, A.record_spec ?_⟩
    rw [← h, record, dite_eq_left ht]

theorem matching [WellFoundedLT ι] {J : Set ι} (hl : IsLowerSet J)
    (hs : Separative (Condition S)) {p p' : ℕ → Condition S} {q : Condition S}
    (hm : A.Covered q p) (he : A.diagram J p = A.diagram J p') (n : ℕ) :
    SameBelow q ((p n).cut J) ((p' n).cut J) :=
  (A.twins_of_eq he).cut hl hs (fun n i hi => hm n i hi.1) n

end Labels
end Michael.Iteration
