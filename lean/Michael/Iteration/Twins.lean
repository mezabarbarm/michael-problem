module

public import Michael.Iteration.Separative
public import Michael.Forcing.Skolem

/-!
# Appendix A.3: invariance under matching countable diagrams

A diagram lists countably many conditions and their coordinate decisions
in the earlier forcing. The comparison below a master depends only on
the decision tests for the first diagram. Later applications count these
diagrams directly, without constructing the ambient H(χ).
-/

@[expose] public section

open Set BooleanValued BooleanValued.BVSet
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Iteration

variable {ι : Type} [LinearOrder ι] {S : System ι} {R : Presentation S} {L : Type}

/-- Ground-sized labels for the possible coordinate values. Labels need
not be unique and can name different objects at different stages. -/
structure Labels (R : Presentation S) (L : Type) where
  name : ∀ i, L → BVSet.{0,0} (Completion (R.P i))
  total : ∀ i (x : S.C i), (⨆ b, (decode (R.code i x) =ᴮ name i b)) = ⊤

namespace Labels

variable (A : Labels R L)

def Decides (i : ι) (p d : Condition S) (b : L) : Prop :=
  value (R.identify i (d.project (Iio i))) ≤ (decode (R.code i (p i)) =ᴮ A.name i b)

def test (i : ι) (p : Condition S) : Set (Condition S) :=
  {d | ∃ b, A.Decides i p d b}

theorem dense_test (i : ι) (p : Condition S) : External.Dense (A.test i p) := by
  intro q
  let r := R.identify i (q.project (Iio i))
  have h : Forces (value r) (⨆ b, (decode (R.code i (p i)) =ᴮ A.name i b)) :=
    le_top.trans_eq (A.total _ _).symm
  obtain ⟨s,hs,b,hb⟩ := forces_iSup_iff.mp h r le_rfl
  obtain ⟨t,rfl⟩ := (R.identify i).surjective s
  obtain ⟨d,hd,he,_⟩ := Condition.lift_project (IsLowerSet.Iio i)
    q t ((R.identify i).le_iff_le.mp hs)
  exact ⟨d,⟨b,by unfold Decides; rw [he]; exact hb⟩,hd⟩

theorem decides_mono {i : ι} {p d s : Condition S} {b : L} (h : A.Decides i p d b)
    (hs : s ≤ d.cut (Iio i)) : A.Decides i p s b := by
  have hle : s.project (Iio i) ≤ d.project (Iio i) :=
    (Condition.project_le_iff (IsLowerSet.Iio i)).mpr hs
  exact (value_mono ((R.identify i).monotone hle)).trans h

theorem cmp_agree {i : ι} {p p' s : Condition S} {b : L}
    (h : A.Decides i p s b) (h' : A.Decides i p' s b) :
    S.cmp i (prior s.coord i) (s i) (p i) ↔ S.cmp i (prior s.coord i) (s i) (p' i) := by
  rw [R.cmp_iff,R.cmp_iff]
  have he := (R.iterand i).cmp_right (decode (R.code i (s i)))
  exact (subst_iff h he).trans (subst_iff h' he).symm

end Labels

/-- Membership comparisons after strengthening the fixed master. -/
def SameBelow (q p p' : Condition S) : Prop := ∀ r ≤ q, r ≤ p ↔ r ≤ p'

theorem sameBelow_of_dense (hs : Separative (Condition S)) {q p p' : Condition S}
    (h : ∀ r ≤ q, ∃ s ≤ r, s ≤ p ↔ s ≤ p') : SameBelow q p p' := by
  intro r hr
  constructor
  · intro hp
    by_contra hn
    obtain ⟨s,hsr,hno⟩ := hs _ _ hn
    obtain ⟨t,ht,he⟩ := h s (hsr.trans hr)
    exact hno ⟨t,ht,he.mp (ht.trans (hsr.trans hp))⟩
  · intro hp
    by_contra hn
    obtain ⟨s,hsr,hno⟩ := hs _ _ hn
    obtain ⟨t,ht,he⟩ := h s (hsr.trans hr)
    exact hno ⟨t,ht,he.mpr (ht.trans (hsr.trans hp))⟩

theorem SameBelow.boolean {q p p' : Condition S} (h : SameBelow q p p') :
    value q ⊓ value p = value q ⊓ value p' := by
  apply Projection.completion_ext
  intro r
  simp only [le_inf_iff,value_le_value]
  constructor
  · rintro ⟨hrq,hrp⟩
    refine ⟨hrq,fun s hs => ?_⟩
    obtain ⟨t,ht,htq⟩ := hrq s hs
    obtain ⟨u,hu,hup⟩ := hrp t (ht.trans hs)
    exact ⟨u,hu.trans ht,(h u (hu.trans htq)).mp hup⟩
  · rintro ⟨hrq,hrp⟩
    refine ⟨hrq,fun s hs => ?_⟩
    obtain ⟨t,ht,htq⟩ := hrq s hs
    obtain ⟨u,hu,hup⟩ := hrp t (ht.trans hs)
    exact ⟨u,hu.trans ht,(h u (hu.trans htq)).mpr hup⟩

theorem le_cut_iff_successors (r p : Condition S) {J : Set ι} (hJ : IsLowerSet J) :
    r ≤ p.cut J ↔ ∀ i ∈ p.support ∩ J, r ≤ p.cut (Iic i) := by
  rw [Condition.le_iff_successors,Condition.support_cut]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [Condition.project_le_iff (IsLowerSet.Iic i)]
  exact iff_of_eq (congrArg (fun x => r ≤ x) (Condition.cut_cut p (hJ.Iic_subset hi.2)))

theorem le_successor_iff (r p : Condition S) (i : ι) :
    r ≤ p.cut (Iic i) ↔ r ≤ p.cut (Iio i) ∧ S.cmp i (prior r.coord i) (r i) (p i) := by
  constructor
  · intro h
    have hpre := h.trans ((p.cut (Iic i)).le_cut (Iio i))
    rw [Condition.cut_cut _ Iio_subset_Iic_self] at hpre
    exact ⟨hpre, by simpa only [Condition.cut_mem p (mem_Iic.mpr le_rfl)] using h i⟩
  · rintro ⟨h,hi⟩ j
    rcases lt_trichotomy j i with hji | rfl | hji
    · rw [Condition.cut_mem _ (mem_Iic.mpr hji.le)]
      simpa only [Condition.cut_mem p (mem_Iio.mpr hji)] using h j
    · rw [Condition.cut_mem _ (mem_Iic.mpr le_rfl)]
      exact hi
    · rw [Condition.cut_out _ (show j ∉ Iic i from not_le.mpr hji)]
      exact S.top _ _ _

namespace Labels

variable (A : Labels R L)

/-- Agreement of the supports and the coordinate labels chosen on the
first side, restricted to a common initial segment. -/
structure Twins (J : Set ι) (p p' : ℕ → Condition S) : Prop where
  support : ∀ n, (p n).support ∩ J = (p' n).support ∩ J
  agree : ∀ n i, i ∈ (p n).support ∩ J → ∀ k, p k ∈ A.test i (p n) →
    ∃ b, A.Decides i (p n) (p k) b ∧ A.Decides i (p' n) (p' k) b

variable {A} {J : Set ι} {p p' : ℕ → Condition S} {q : Condition S}

theorem Twins.limit (h : A.Twins J p p') {I : Set ι} (hl : IsLowerSet I) (hi : I ⊆ J)
    (hprev : ∀ i ∈ I, ∀ n, SameBelow q ((p n).cut (Iic i)) ((p' n).cut (Iic i))) (n : ℕ) :
    SameBelow q ((p n).cut I) ((p' n).cut I) := by
  intro r hr
  rw [le_cut_iff_successors r _ hl, le_cut_iff_successors r _ hl]
  have he : (p n).support ∩ I = (p' n).support ∩ I := by
    simpa only [inter_assoc,inter_eq_self_of_subset_right hi] using
      congrArg (fun X => X ∩ I) (h.support n)
  rw [he]
  exact forall_congr' fun i => forall_congr' fun hmem => hprev i hmem.2 n r hr

variable [WellFoundedLT ι]

/-- Induction over the common initial segment. Genericity is needed
only for the first list of conditions. -/
theorem Twins.successors (h : A.Twins J p p') (hl : IsLowerSet J)
    (hs : Separative (Condition S))
    (hm : ∀ n i, i ∈ (p n).support ∩ J → PredenseBelow q (A.test i (p n) ∩ range p)) :
    ∀ i ∈ J, ∀ n, SameBelow q ((p n).cut (Iic i)) ((p' n).cut (Iic i)) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi n
    have hsub : Iio i ⊆ J := fun _ hj => hl (le_of_lt hj) hi
    have hpre (k : ℕ) := h.limit (IsLowerSet.Iio i) hsub (fun j hj => ih j hj (hsub hj)) k
    by_cases hn : i ∈ (p n).support
    · apply sameBelow_of_dense hs
      intro r hr
      obtain ⟨d,⟨hd, k, rfl⟩, s,hsr,hsk⟩ := hm n i ⟨hn,hi⟩ r hr
      have hsq := hsr.trans hr
      obtain ⟨b,hb,hb'⟩ := h.agree n i ⟨hn,hi⟩ k hd
      have hc := hsk.trans ((p k).le_cut (Iio i))
      have hc' := (hpre k s hsq).mp hc
      refine ⟨s,hsr,?_⟩
      rw [le_successor_iff,le_successor_iff]
      exact and_congr (hpre n s hsq)
        (A.cmp_agree (A.decides_mono hb hc) (A.decides_mono hb' hc'))
    · have hn' : i ∉ (p' n).support := fun h' =>
        hn (show i ∈ (p n).support ∩ J by rw [h.support]; exact ⟨h',hi⟩).1
      intro r hr
      rw [le_successor_iff,le_successor_iff,Condition.outside hn,Condition.outside hn']
      exact and_congr (hpre n r hr) Iff.rfl

theorem Twins.cut (h : A.Twins J p p') (hl : IsLowerSet J) (hs : Separative (Condition S))
    (hm : ∀ n i, i ∈ (p n).support ∩ J → PredenseBelow q (A.test i (p n) ∩ range p))
    (n : ℕ) : SameBelow q ((p n).cut J) ((p' n).cut J) :=
  h.limit hl (Subset.refl _) (h.successors hl hs hm) n

end Labels
end Michael.Iteration
