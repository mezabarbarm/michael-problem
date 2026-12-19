module
public import Michael.Article.Climb
public import Michael.Ordinals

/-! # Selection on one prefix by a fixed well ordering -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

def index (p : Condition S) := Ordinal.typein WellOrderingRel p

def Select (i : ι) (W : Set (Condition S)) (v w : Condition S) : Prop :=
  v ≤ w ∧ ∀ z ∈ W, index z < index w → ¬ Compatible (v.cut (Iio i)) (z.cut (Iio i))

def Response (i : ι) (W D : Set (Condition S)) : Set (Condition S) :=
  {v ∈ D | ∃ w ∈ W, Select i W v w}

def Challenge (i : ι) (W D : Set (Condition S)) : Set (Condition S) :=
  {p | (∃ v ∈ Response i W D, p ≤ v.cut (Iio i)) ∨
    ∀ w ∈ W, ¬ Compatible p (w.cut (Iio i))}

theorem same_choice {i : ι} {W : Set (Condition S)} {v u w z : Condition S}
    (hw : w ∈ W) (hz : z ∈ W) (hv : Select i W v w) (hu : Select i W u z)
    (h : Compatible (u.cut (Iio i)) (v.cut (Iio i))) : u ≤ w := by
  obtain ⟨r,hr,hr'⟩ := h
  rcases lt_trichotomy (index w) (index z) with e|e|e
  · exact (hu.2 w hw e ⟨r,hr,hr'.trans (Condition.cut_mono (IsLowerSet.Iio i) hv.1)⟩).elim
  · have h' : w = z := Ordinal.typein_injective WellOrderingRel e
    exact h'.symm ▸ hu.1
  · exact (hv.2 z hz e ⟨r,hr',hr.trans (Condition.cut_mono (IsLowerSet.Iio i) hu.1)⟩).elim

theorem challenge_dense (i : ι) (W D : Set (Condition S)) (hd : External.Dense D) :
    External.Dense (Challenge i W D) := by
  intro p
  let J := Iio i
  have hj := IsLowerSet.Iio i
  let C := {w ∈ W | Compatible p (w.cut J)}
  by_cases hc : C.Nonempty
  · obtain ⟨_,⟨w,⟨hw,b,hb,hb'⟩,rfl⟩,hm⟩ := wellFounded_lt.has_min _ (hc.image index)
    let s := w.splice b J
    have sw : s ≤ w := Condition.splice_le hj hb'
    obtain ⟨v,hv,hvs⟩ := hd s
    have le : v.cut J ≤ b.cut J := (Condition.cut_mono hj hvs).trans_eq
      (Condition.splice_cut _ _ _)
    have sel : Select i W v w := by
      refine ⟨hvs.trans sw,?_⟩
      rintro z hz hlt ⟨u,hu,hz'⟩
      have hu' := hu.trans le
      have hz'' := (Condition.project_le_iff (p := u) (q := z.project J) hj).mpr hz'
      have hbp : b.cut J ≤ p.cut J := Condition.cut_mono hj hb
      have he : p.splice u J ≤ p := Condition.splice_le hj (hu'.trans hbp)
      have hze : p.splice u J ≤ z.cut J :=
        (Condition.project_le_iff (p := p.splice u J) (q := z.project J) hj).mp
          ((Condition.splice_cut p u J).le.trans hz'')
      exact hm (index z) ⟨z,⟨hz,_,he,hze⟩,rfl⟩ hlt
    have hpb : v.cut J ≤ p.cut J := le.trans (Condition.cut_mono hj hb)
    let t := p.splice (v.cut J) J
    have ht : t ≤ p := Condition.splice_le hj hpb
    have ht' : t ≤ v.cut J := (t.le_cut J).trans_eq
      ((Condition.splice_cut p (v.cut J) J).trans (Condition.cut_cut v Subset.rfl))
    exact ⟨t,Or.inl ⟨v,⟨hv,w,hw,sel⟩,ht'⟩,ht⟩
  exact ⟨p,Or.inr (fun w hw h => hc ⟨w,hw,h⟩),le_rfl⟩

theorem trim {I : Set ι} {p : Condition S} (h : p.support ⊆ I) (J : Set ι) :
    p.cut (I ∩ J) = p.cut J := by
  rw [← Condition.cut_cut p (show I ∩ J ⊆ J from inter_subset_right)]
  apply Condition.cut_eq_self
  rw [Condition.support_cut]
  exact fun _ hi => ⟨h hi.1,hi.2⟩

end Michael.Article.Advance
end
