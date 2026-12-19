module
public import Michael.Iteration.Twins

/-! # Generic form of Lemma A.1

The trace records only the sorts used from an elementary submodel:
indices, coded ordinal values, conditions and the dense test sets.
The initial segment is relative to each trace. It need not be an
initial segment of the ambient iteration. No master for N is needed.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Set Order Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Twins

variable {ι L : Type} [LinearOrder ι] [LinearOrder L]
  {S : System ι} {R : Presentation S} {A : Labels R L}

theorem ordinals_fixed {X Y : Set L} [WellFoundedLT L] (hY : IsLowerSet Y) (f : X ≃o Y)
    (x : X) : (f x).val ≤ x.val := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra! h
    let y : Y := ⟨x.val,hY h.le (f x).property⟩
    have hy : f.symm y < x := (f.symm.lt_iff_lt.mpr (show y < f x from h)).trans_eq
      (f.symm_apply_apply x)
    have hle := ih (f.symm y) hy
    rw [f.apply_symm_apply] at hle
    exact (not_le.mpr (show (f.symm y).val < x.val from hy)) hle

structure Trace (A : Labels R L) where
  indices : Set ι
  codes : Set L
  poset : Set (Condition S)
  dense : Set (Set (Condition S))
  countable : poset.Countable
  lower : IsLowerSet codes
  supports : ∀ p ∈ poset, p.support ⊆ indices
  tests : ∀ i ∈ indices, ∀ p ∈ poset, A.test i p ∈ dense
  witness : ∀ i ∈ indices, ∀ p ∈ poset, ∀ d ∈ poset,
    d ∈ A.test i p → ∃ b ∈ codes, A.Decides i p d b

structure Iso (M N : Trace A) where
  index : M.indices ≃o N.indices
  code : M.codes ≃o N.codes
  cond : M.poset ≃ N.poset
  support : ∀ (p : M.poset) (i : M.indices),
    i.val ∈ p.val.support ↔ (index i).val ∈ (cond p).val.support
  decisions : ∀ (i : M.indices) (p d : M.poset) (b : M.codes), A.Decides i.val p.val d.val b.val →
    A.Decides (index i).val (cond p).val (cond d).val (code b).val

structure Common {M N : Trace A} (f : Iso M N) (I : Set ι) : Prop where
  left : I ⊆ M.indices
  right : I ⊆ N.indices
  initM : ∀ i ∈ I, ∀ j ∈ M.indices, j < i → j ∈ I
  initN : ∀ i ∈ I, ∀ j ∈ N.indices, j < i → j ∈ I
  fixed : ∀ i (hi : i ∈ I), (f.index ⟨i,left hi⟩).val = i

variable {G : PFilter (Condition S)} {M N : Trace A} {f : Iso M N} {I : Set ι}

def GenericIn (G : PFilter (Condition S)) (M : Trace A) : Prop :=
  ∀ D ∈ M.dense, External.Dense D → ∃ d ∈ M.poset, d ∈ D ∧ d ∈ G

def Reads (G : PFilter (Condition S)) (M : Trace A) (I : Set ι) : Prop :=
  ∀ p ∈ M.poset, External.Meets G (successorTest p) ∧
    ∀ i ∈ I, External.Meets G (successorTest (p.cut (Iio i)))

theorem at_cut {p : Condition S} {J : Set ι} (hJ : IsLowerSet J)
    (hm : External.Meets G (successorTest (p.cut J))) :
    p.cut J ∈ G ↔ ∀ i ∈ p.support ∩ J, p.cut (Iic i) ∈ G := by
  rw [mem_iff_successors hm,Condition.support_cut]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [mem_projection_iff]
  change (p.cut J).cut (Iic i) ∈ G ↔ _
  rw [Condition.cut_cut _ (hJ.Iic_subset hi.2)]

theorem move {i : ι} {p q d e : Condition S} {b : L}
    (hd : A.Decides i p d b) (he : A.Decides i q e b)
    (hdg : d.cut (Iio i) ∈ G) (heg : e.cut (Iio i) ∈ G)
    (hpre : p.cut (Iio i) ∈ G → q.cut (Iio i) ∈ G)
    (hp : p.cut (Iic i) ∈ G) : q.cut (Iic i) ∈ G := by
  have h := (p.cut (Iic i)).le_cut (Iio i)
  rw [Condition.cut_cut _ Iio_subset_Iic_self] at h
  have hq := hpre (PFilter.mem_of_le h hp)
  obtain ⟨s,hsg,hsd,hse⟩ := G.directed _ hdg _ heg
  obtain ⟨t,htg,htp,htq⟩ := G.directed _ hp _ hq
  obtain ⟨u,hug,hus,hut⟩ := G.directed _ hsg _ htg
  have cmp := A.cmp_agree (A.decides_mono hd (hus.trans hsd)) (A.decides_mono he (hus.trans hse))
  exact PFilter.mem_of_le ((le_successor_iff u q i).mpr
    ⟨hut.trans htq,cmp.mp ((le_successor_iff u p i).mp (hut.trans htp)).2⟩) hug

theorem limit_step (h : Common f I) (hg : Reads G M I) (hn : Reads G N I)
    {i : ι} (hi : i ∈ I)
    (prev : ∀ j < i, j ∈ I → ∀ p : M.poset,
      p.val.cut (Iic j) ∈ G ↔ (f.cond p).val.cut (Iic j) ∈ G) (p : M.poset) :
    p.val.cut (Iio i) ∈ G ↔ (f.cond p).val.cut (Iio i) ∈ G := by
  rw [at_cut (IsLowerSet.Iio i) ((hg _ p.property).2 i hi),
    at_cut (IsLowerSet.Iio i) ((hn _ (f.cond p).property).2 i hi)]
  have eq : p.val.support ∩ Iio i = (f.cond p).val.support ∩ Iio i := by
    ext j
    by_cases hj : j ∈ I
    · have he := f.support p ⟨j,h.left hj⟩
      rw [h.fixed j hj] at he
      exact and_congr he Iff.rfl
    exact iff_of_false (fun hj' => hj (h.initM _ hi _ (M.supports _ p.property hj'.1) hj'.2))
      (fun hj' => hj (h.initN _ hi _ (N.supports _ (f.cond p).property hj'.1) hj'.2))
  rw [← eq]
  exact forall_congr' fun j => forall_congr' fun hj =>
    prev j hj.2 (h.initM i hi _ (M.supports _ p.property hj.1) hj.2) p

theorem lemma_A_1 [WellFoundedLT ι] [WellFoundedLT L]
    (h : Common f I) (hg : Reads G M I) (hn : Reads G N I) (gen : GenericIn G M) :
    (∀ i ∈ I, ∀ p : M.poset,
      (p.val.cut (Iio i) ∈ G ↔ (f.cond p).val.cut (Iio i) ∈ G) ∧
      (p.val.cut (Iic i) ∈ G ↔ (f.cond p).val.cut (Iic i) ∈ G)) ∧
    (I = M.indices → I = N.indices → ∀ p : M.poset, p.val ∈ G ↔ (f.cond p).val ∈ G) := by
  have all : ∀ i ∈ I, ∀ p : M.poset,
      (p.val.cut (Iio i) ∈ G ↔ (f.cond p).val.cut (Iio i) ∈ G) ∧
      (p.val.cut (Iic i) ∈ G ↔ (f.cond p).val.cut (Iic i) ∈ G) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi p
      have pre := limit_step h hg hn hi (fun j hj hJ a => (ih j hj hJ a).2)
      refine ⟨pre p,?_⟩
      obtain ⟨d,hd,hd',hdg⟩ := gen _ (M.tests _ (h.left hi) _ p.property) (A.dense_test i p.val)
      obtain ⟨b,hb,hdec⟩ := M.witness _ (h.left hi) _ p.property _ hd hd'
      have hdec' := f.decisions ⟨i,h.left hi⟩ p ⟨d,hd⟩ ⟨b,hb⟩ hdec
      have hval : (f.code ⟨b,hb⟩).val = b := by
        have hle := ordinals_fixed M.lower f.code.symm (f.code ⟨b,hb⟩)
        rw [f.code.symm_apply_apply] at hle
        exact le_antisymm (ordinals_fixed N.lower f.code _) hle
      rw [h.fixed i hi,hval] at hdec'
      have dg := PFilter.mem_of_le (d.le_cut (Iio i)) hdg
      have eg := (pre ⟨d,hd⟩).mp dg
      exact ⟨move hdec hdec' dg eg (pre p).mp,move hdec' hdec eg dg (pre p).mpr⟩
  refine ⟨all,?_⟩
  intro hm hn' p
  rw [mem_iff_successors (hg _ p.property).1,mem_iff_successors (hn _ (f.cond p).property).1]
  have left : p.val.support ⊆ I := hm.symm ▸ M.supports _ p.property
  have right : (f.cond p).val.support ⊆ I := hn'.symm ▸ N.supports _ (f.cond p).property
  have eq : p.val.support = (f.cond p).val.support := by
    ext i
    by_cases hi : i ∈ I
    · have he := f.support p ⟨i,h.left hi⟩
      rw [h.fixed _ hi] at he
      exact he
    exact iff_of_false (mt (@left i) hi) (mt (@right i) hi)
  rw [← eq]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [mem_projection_iff,mem_projection_iff]
  exact (all i (left hi) p).2

end Michael.Article.Twins
end
