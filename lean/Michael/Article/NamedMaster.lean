module
public import Michael.Article.NamedDecision

/-! # From a master in a named order to a master at the next stage -/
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

variable {M : Set (Condition S)} {E : Set (Set (Condition S))}
variable {q : Condition S} {D : Set (Condition S)}

def Covers (M : Set (Condition S)) (q : Condition S)
    (x : (R.iterand i).Coord) (D : Set (Condition S)) : Prop :=
  ∀ p ≤ pr R i q, ∀ y, value p ≤ (R.iterand i).compare y x →
    ∃ r ≤ p, ∃ v ∈ names R i M, value r ≤ (decode v ∈ᴮ sectionName R i D) ∧
      ∃ z, value r ≤ (R.iterand i).compare z y ∧ value r ≤ (R.iterand i).compare z v

theorem covers_dense {x} (h : Master (R.iterand i) (names R i M) (sets R i E) x)
    (hd : D ∈ E) (den : External.Dense D) : Covers R i M q x D := by
  intro p _ y hy
  have a := hy.trans (h _ (mem_image_of_mem _ hd) (dense_section R i den) y)
  obtain ⟨s,hs,v,hv⟩ := Completion.forces_iSup_iff.mp a p le_rfl
  have c : value s ≤ (R.iterand i).common y v.val := hv.trans inf_le_right
  obtain ⟨r,hr,z,hz⟩ := Completion.forces_iSup_iff.mp c s le_rfl
  exact ⟨r,hr.trans hs,v.val,v.property,(value_mono hr).trans (hv.trans inf_le_left),
    z,hz.trans inf_le_left,hz.trans inf_le_right⟩

theorem covers_request (hq : q.support ⊆ Iio i) (hit : Hit q (Iio i) (D ∩ M))
    (ha : pick (R.iterand i) (sectionName R i D) ∈ names R i M) {x}
    (hx : (R.iterand i).compare x (pick (R.iterand i) (sectionName R i D)) = ⊤) :
    Covers R i M q x D := by
  intro p hp y hy
  obtain ⟨r,hr,d,hd,hv⟩ := hit_prefix R i hq hit hp
  have h := (value_mono hv).trans (included R i hd.1)
  refine ⟨r,hr,_,ha,h.trans ((selector _ _).choose_spec _),y,?_,?_⟩
  · exact le_top.trans_eq ((R.iterand i).compare_refl _).symm
  · exact (le_inf ((value_mono hr).trans hy) (le_top.trans_eq hx.symm)).trans
      ((R.iterand i).compare_trans ..)


theorem at_stage (h : Decisions R i M E) (hq : q.support ⊆ Iio i)
    (test : ∀ U ∈ E, External.Dense U → Hit q (Iio i) (U ∩ M))
    (hd : D ∈ E) {x : S.C i} (cov : Covers R i M q (R.code i x) D) :
    MeetsAt i q x (D ∩ M) := by
  intro r hr y hy
  obtain ⟨u,hu,v,hv,he,z,le,le'⟩ := cov _ (mono_pr R i hr) (R.code i y)
    ((R.cmp_iff i r y x).mp hy)
  obtain ⟨s,hs,d,hd',hw⟩ := in_model R i h hq test hd hv (hu.trans (mono_pr R i hr)) he
  obtain ⟨b,rfl⟩ := R.onto i z
  obtain ⟨a,rfl⟩ := realize R i s
  refine ⟨d,hd',a,(pr_iff R i).mp (hs.trans hu),(pr_iff R i).mp hw.1,b,
    (R.cmp_iff i a b y).mpr ((value_mono hs).trans le),(R.cmp_iff i a b _).mpr ?_⟩
  exact (le_inf ((value_mono hs).trans le') hw.2).trans ((R.iterand i).compare_trans ..)

end Michael.Article.Named
end
