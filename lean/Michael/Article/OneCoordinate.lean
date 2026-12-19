module
public import Michael.Article.MasterHull
public import Michael.Iteration.Twins

/-! # Single-iterand masters and extension across a successor
The comparison at i depends only on coordinates strictly before i.
MeetsAt says that the section of W in the i-th forcing is predense
below the named condition x, over the prefix q. It quantifies over
one stronger name y at a time and allows strengthening the prefix.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

def MeetsAt (i : ι) (q : Condition S) (x : S.C i) (W : Set (Condition S)) : Prop :=
  ∀ r ≤ q, ∀ y : S.C i, S.cmp i (prior r.coord i) y x →
    ∃ w ∈ W, ∃ v ≤ r.cut (Iio i), v ≤ w.cut (Iio i) ∧
    ∃ z : S.C i, S.cmp i (prior v.coord i) z y ∧ S.cmp i (prior v.coord i) z (w i)

theorem extend_at {i : ι} {q : Condition S} {x : S.C i} {W : Set (Condition S)}
    (hq : q.support ⊆ Iio i) (h : MeetsAt i q x W) :
    Hit (q.replace i x) (Iic i) W := by
  intro r hr
  have hpre (p : Condition S) (z : S.C i) : (p.replace i z).cut (Iio i) = p.cut (Iio i) :=
    congrArg Subtype.val (Condition.project_replace p i z)
  have le : r ≤ q := by
    have e := hr.trans ((q.replace i x).le_cut (Iio i))
    rwa [hpre,Condition.cut_eq_self hq] at e
  have cmp := hr i
  rw [Condition.replace_same] at cmp
  obtain ⟨w,hw,v,hvr,hvw,z,hz,hz'⟩ := h r le (r i) cmp
  let s := v.replace i z
  have he : prior s.coord i = prior v.coord i :=
    prefix_congr fun _ h => Condition.replace_ne _ (ne_of_lt h) _
  have hh (p : Condition S) (hvp : v ≤ p.cut (Iio i))
      (hcp : S.cmp i (prior v.coord i) z (p i)) : s ≤ p.cut (Iic i) := by
    apply (le_successor_iff s p i).mpr
    constructor
    · refine (s.le_cut (Iio i)).trans ?_
      rw [show s.cut (Iio i) = _ from hpre v z]
      exact (Condition.project_le_iff (q := p.project (Iio i)) (IsLowerSet.Iio i)).mpr hvp
    · rw [he,show s i = z from Condition.replace_same _ _ _]
      exact hcp
  have le' := Condition.splice_le (IsLowerSet.Iic i) (hh r hvr hz)
  have hw' : r.splice s (Iic i) ≤ w.cut (Iic i) := by
    apply (Condition.project_le_iff (q := w.project (Iic i)) (IsLowerSet.Iic i)).mp
    exact (Condition.splice_cut r s (Iic i)).le.trans
      ((Condition.project_le_iff (q := w.project (Iic i)) (IsLowerSet.Iic i)).mpr (hh w hvw hz'))
  exact ⟨w,hw,_,le',hw'⟩

namespace Hull
variable (H : Hull S)

/-- Properness at a single iterand in the master formulation. A
projected condition from the countable model can be chosen from W.
The one name x meets this request and all dense tests of the model.
This is the only forcing-specific, single-coordinate input. -/
def OneStep : Prop :=
  ∀ i ∈ H.I, ∀ q, H.data.Good (H.data.pre i) q →
    ∀ W ∈ H.E, Hit q (Iio i) (W ∩ H.M) →
    ∃ x : S.C i, MeetsAt i q x (W ∩ H.M) ∧
      ∀ n, MeetsAt i q x (H.dense n ∩ H.M)

theorem successors (one : H.OneStep) : H.data.Successors := by
  rintro i hi q hq _ ⟨W,hW,rfl⟩ hw
  obtain ⟨x,hw',hall⟩ := one i hi q hq W hW (H.pre_hit.mp hw)
  have pre : q.support ⊆ Iio i := fun _ h => (hq.1 h).2
  let t := q.replace i x
  have post (U : Set (Condition S)) (he : MeetsAt i q x (U ∩ H.M)) :
      Hit t (H.data.post i) (U ∩ H.M) := by
    intro r hr
    obtain ⟨w,hw,hc⟩ := extend_at pre he r hr
    refine ⟨w,hw,?_⟩
    change Compatible r (w.cut (H.I ∩ Iic i))
    rwa [trim (H.support w hw.2)]
  have st : t.support ⊆ H.data.post i := by
    intro j hj
    by_cases eq : j = i
    · subst j
      exact ⟨hi,le_rfl⟩
    have h : j ∈ q.support := fun e => hj ((Condition.replace_ne q eq x).trans e)
    exact ⟨(hq.1 h).1,(pre h).le⟩
  refine ⟨t,⟨st,fun n => post _ (hall n)⟩,?_,post _ hw'⟩
  change t.cut (H.I ∩ Iio i) = q
  rw [trim (show t.support ⊆ H.I from fun _ h => (st h).1)]
  exact (congrArg Subtype.val (Condition.project_replace q i x)).trans (Condition.cut_eq_self pre)

end Hull
end Michael.Article.Advance
end
