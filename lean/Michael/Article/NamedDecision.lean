module
public import Michael.Article.NamedSection

/-! # Reading a section in a countable model
A dense decision test recovers a witness from the ground-model trace.
The prefix master condition, not a master for the whole iteration,
is used in this argument. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open scoped Classical
noncomputable section
namespace Michael.Article.Named
open Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}
variable (R : Presentation S) (i : ι)

def Yes (D : Set (Condition S)) (x : (R.iterand i).Coord) (p : R.P i) : Prop :=
  ∃ d ∈ D, Witness R i p x d

def decision (D : Set (Condition S)) (x : (R.iterand i).Coord) : Set (Condition S) :=
  {v | Yes R i D x (pr R i v) ∨ ∀ r ≤ pr R i v, ¬ Yes R i D x r}

theorem decision_dense (D : Set (Condition S)) (x : (R.iterand i).Coord) :
    External.Dense (decision R i D x) := by
  intro p
  by_cases h : ∃ r ≤ pr R i p, Yes R i D x r
  · obtain ⟨r,hr,hy⟩ := h
    obtain ⟨t,rfl⟩ := (R.identify i).surjective r
    obtain ⟨u,hu,he,_⟩ := Condition.lift_project (IsLowerSet.Iio i) p t
      ((R.identify i).le_iff_le.mp hr)
    exact ⟨u,Or.inl (show Yes R i D x (pr R i u) by unfold pr; rw [he]; exact hy),hu⟩
  · exact ⟨p,Or.inr (fun r hr h' => h ⟨r,hr,h'⟩),le_rfl⟩


theorem hit_prefix {q : Condition S} (hq : q.support ⊆ Iio i)
    {W : Set (Condition S)} (h : Hit q (Iio i) W)
    {p : R.P i} (hp : p ≤ pr R i q) :
    ∃ r ≤ p, ∃ w ∈ W, r ≤ pr R i w := by
  obtain ⟨v,hv⟩ := realize R i p
  subst p
  have hv' := (pr_iff R i).mp hp
  rw [Condition.cut_eq_self hq] at hv'
  obtain ⟨w,hw,t,ht,ht'⟩ := h v hv'
  exact ⟨pr R i t,mono_pr R i ht,w,hw,(pr_iff R i).mpr ht'⟩

abbrev names (M : Set (Condition S)) := atName R i '' M
abbrev sets (E : Set (Set (Condition S))) := sectionName R i '' E

structure Decisions (M : Set (Condition S)) (E : Set (Set (Condition S))) : Prop where
  test : ∀ D ∈ E, ∀ x ∈ names R i M, decision R i D x ∈ E
  find : ∀ D ∈ E, ∀ x ∈ names R i M, ∀ p ∈ M,
    Yes R i D x (pr R i p) → Yes R i (D ∩ M) x (pr R i p)


variable {M : Set (Condition S)} {E : Set (Set (Condition S))}
variable {q : Condition S} {D : Set (Condition S)}

theorem in_model (h : Decisions R i M E) (hq : q.support ⊆ Iio i)
    (test : ∀ U ∈ E, External.Dense U → Hit q (Iio i) (U ∩ M))
    (hd : D ∈ E) {x} (hx : x ∈ names R i M)
    {p : R.P i} (hp : p ≤ pr R i q) (he : value p ≤ (decode x ∈ᴮ sectionName R i D)) :
    ∃ r ≤ p, Yes R i (D ∩ M) x r := by
  obtain ⟨s,hs,d,hd',hw⟩ := read_section R i he
  obtain ⟨r,hr,v,⟨hv,hv'⟩,hle⟩ := hit_prefix R i hq
    (test _ (h.test D hd x hx) (decision_dense R i D x)) (hs.trans hp)
  have yes : Yes R i D x (pr R i v) := by
    rcases hv with a|a
    · exact a
    · exact (a r hle ⟨d,hd',Witness.mono R i hw hr⟩).elim
  obtain ⟨b,hb,w⟩ := h.find D hd x hx v hv' yes
  exact ⟨r,hr.trans hs,b,hb,Witness.mono R i w hle⟩

end Michael.Article.Named
end
