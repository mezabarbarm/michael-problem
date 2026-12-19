module
public import Michael.Article.NamedProper

/-! # A name for the section of a set of iteration conditions -/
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

def pr (p : Condition S) := R.identify i (p.project (Iio i))
def atName (p : Condition S) := R.code i (p i)
def rep (x : (R.iterand i).Coord) : Condition S :=
  (⊤ : Condition S).replace i ((R.onto i x).choose)

theorem at_rep (x : (R.iterand i).Coord) : atName R i (rep R i x) = x := by
  unfold atName rep
  rw [Condition.replace_same]
  exact (R.onto i x).choose_spec

theorem mono_pr {p t : Condition S} (h : p ≤ t) : pr R i p ≤ pr R i t :=
  (R.identify i).monotone (Condition.project_mono (IsLowerSet.Iio i) h)

theorem pr_iff {p t : Condition S} : pr R i p ≤ pr R i t ↔ p ≤ t.cut (Iio i) :=
  (R.identify i).le_iff_le.trans
    (Condition.project_le_iff (q := t.project (Iio i)) (IsLowerSet.Iio i))

theorem realize (r : R.P i) : ∃ p : Condition S, pr R i p = r := by
  obtain ⟨t,rfl⟩ := (R.identify i).surjective r
  exact ⟨t.val,congrArg (R.identify i) (Condition.project_id t)⟩

def sectionName (D : Set (Condition S)) : BVSet.{0,0} (Completion (R.P i)) :=
  BVSet.mk D (fun d => decode (atName R i d.val)) (fun d => value (pr R i d.val))

theorem included {D : Set (Condition S)} {d} (hd : d ∈ D) :
    value (pr R i d) ≤ (decode (atName R i d) ∈ᴮ sectionName R i D) :=
  le_iSup_of_le (⟨d,hd⟩ : D) (le_inf le_rfl (le_top.trans_eq (bvEq_refl _).symm))

theorem dense_section {D : Set (Condition S)} (hd : External.Dense D) :
    Dense (R.iterand i) (sectionName R i D) := by
  intro z
  apply Completion.eq_top_iff.mpr
  intro p
  apply Completion.forces_iSup_iff.mpr
  intro r _
  obtain ⟨u,hu⟩ := realize R i r
  let v := u.replace i (R.onto i z).choose
  have e : pr R i v = r := (congrArg (R.identify i) (Condition.project_replace ..)).trans hu
  have a : atName R i v = z := by
    unfold atName v
    rw [Condition.replace_same]
    exact (R.onto i z).choose_spec
  obtain ⟨d,hd',le⟩ := hd v
  refine ⟨pr R i d,(mono_pr R i le).trans_eq e,atName R i d,le_inf (included R i hd') ?_⟩
  rw [← a]
  exact R.le_at le i

def Witness (p : R.P i) (x : (R.iterand i).Coord) (d : Condition S) : Prop :=
  p ≤ pr R i d ∧ value p ≤ (R.iterand i).compare x (atName R i d)

theorem read_section {D : Set (Condition S)} {p : R.P i} {x : (R.iterand i).Coord}
    (h : value p ≤ (decode x ∈ᴮ sectionName R i D)) :
    ∃ r ≤ p, ∃ d ∈ D, Witness R i r x d := by
  change value p ≤ ⨆ d : D, value (pr R i d.val) ⊓ (decode x =ᴮ decode (atName R i d.val)) at h
  obtain ⟨s,hs,d,he⟩ := Completion.forces_iSup_iff.mp h p le_rfl
  obtain ⟨r,hr,hr'⟩ := value_le_value.mp (he.trans inf_le_left) s le_rfl
  refine ⟨r,hr.trans hs,d.val,d.property,hr', (value_mono hr).trans ?_⟩
  have eq := he.trans inf_le_right
  exact (subst_iff eq ((R.iterand i).cmp_left (decode (atName R i d.val)))).mpr
    (le_top.trans_eq ((R.iterand i).compare_refl _).symm)

theorem Witness.mono {r p : R.P i} {x : (R.iterand i).Coord} {d : Condition S}
    (h : Witness R i p x d) (hr : r ≤ p) : Witness R i r x d :=
  ⟨hr.trans h.1,(value_mono hr).trans h.2⟩

end Michael.Article.Named
end
