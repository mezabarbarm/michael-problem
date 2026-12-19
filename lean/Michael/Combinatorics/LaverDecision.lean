module

public import Michael.Combinatorics.Laver

/-!
# Pure decision for finite dense colorings, the first part of Lemma 9.1

A decision is formulated in the regular open sense. It means that
extensions explicitly labeled with the given color are dense below the
condition. No Boolean name or forcing semantics is assumed here.
-/

@[expose] public section

open Set Filter

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry} {P Q R : Laver U}

/-- A set of conditions is dense below `P`. -/
def DenseBelow (P : Laver U) (D : Laver U → Prop) : Prop :=
  ∀ Q ≤ P, ∃ R ≤ Q, D R

theorem DenseBelow.mono {D : Laver U → Prop} (h : DenseBelow P D) (hle : Q ≤ P) :
    DenseBelow Q D :=
  fun R hr => h R (hr.trans hle)

/-- Amalgamate decisions made separately below many immediate successors.
The chosen family is predense below the resulting pure extension. -/
theorem amalgamate (R : Laver U) (A : Set Entry) (ha : A ∈ U)
    (T : A → Laver U) (hT : ∀ e, T e ≤ R)
    (hst : ∀ e, (T e).stem = e.val :: R.stem) :
    ∃ Q, Pure Q R ∧ ∀ P ≤ Q, ∃ e, ∃ S ≤ P, S ≤ T e := by
  let B := {t : Node | t = R.stem ∨ ∃ e, t ∈ (T e).nodes}
  have hB : B ⊆ R.nodes := by
    rintro t (rfl | ⟨e, he⟩)
    · exact R.root
    · exact le_iff.mp (hT e) he
  let Q : Laver U := {
    nodes := B
    stem := R.stem
    root := Or.inl rfl
    over := fun t ht => R.over t (hB ht)
    increasing := fun t ht => R.increasing t (hB ht)
    closed := by
      intro s t hs ht hts
      by_cases he : t = R.stem
      · exact Or.inl he
      rcases hs with rfl | ⟨e, hs'⟩
      · exact (he (hts.eq_of_length_le ht.length_le)).elim
      have hlen : R.stem.length < t.length :=
        lt_of_not_ge (fun h => he (ht.eq_of_length_le h).symm)
      have hle : (T e).stem.length ≤ t.length := by
        rw [hst e, List.length_cons]
        exact hlen
      exact Or.inr ⟨e, (T e).closed hs'
        (List.suffix_of_suffix_length_le ((T e).over _ hs') hts hle) hts⟩
    split := by
      rintro t (rfl | ⟨e, he⟩)
      · refine U.mem_of_superset ha ?_
        intro a h
        let e : A := ⟨a, h⟩
        exact Or.inr ⟨e, (hst e) ▸ (T e).root⟩
      · exact U.mem_of_superset ((T e).split t he) fun _ hw => Or.inr ⟨e, hw⟩ }
  refine ⟨Q, ⟨le_iff.mpr hB, rfl⟩, ?_⟩
  intro P hp
  rcases (show P.stem ∈ B from stem_mem hp) with he | ⟨e, he⟩
  · obtain ⟨x, hx, hmem⟩ := Ultrafilter.nonempty_of_mem
      (U.inter_mem ha (P.split _ P.root))
    let e : A := ⟨x, hx⟩
    have eq : (P.below (x :: P.stem) hmem).stem = (T e).stem := by
      rw [hst]
      exact congrArg (List.cons x) he
    obtain ⟨S, hs, ht⟩ := pair eq
    exact ⟨e, S, hs.1.trans (below_le _), ht.1⟩
  · have eq : P.stem = ((T e).below P.stem he).stem := rfl
    obtain ⟨S, hs, ht⟩ := pair eq
    exact ⟨e, S, hs.1, ht.1.trans (below_le _)⟩

/-- If every condition has a labeled refinement and labels persist under
strengthening, a pure extension has one label densely below it. No
uniqueness of the labels is needed for this step. -/
theorem pure_decision {F : Type*} [Finite F] (R : Laver U)
    (D : Laver U → F → Prop)
    (down : ∀ {S T : Laver U} {a}, S ≤ T → D T a → D S a)
    (dense : DenseBelow R (fun T => ∃ a, D T a)) :
    ∃ Q, Pure Q R ∧ ∃ a, DenseBelow Q (fun T => D T a) := by
  classical
  let H (t : Node) (a : F) := ∃ Q, Q ≤ R ∧ Q.stem = t ∧ DenseBelow Q (fun T => D T a)
  let good (t : Node) := ∃ a, H t a
  have lift (t : Node) (ht : t ∈ R.nodes)
      (hs : {e : Entry | good (e :: t)} ∈ U) : good t := by
    obtain ⟨a, ha⟩ := (Ultrafilter.eventually_exists_iff
      (f := U) (P := fun a e => H (e :: t) a)).mp hs
    let A := {e : Entry | H (e :: t) a}
    have choices (e : A) : ∃ Q, Q ≤ R ∧ Q.stem = e.val :: t ∧
        DenseBelow Q (fun T => D T a) := e.property
    choose T hT hstem hcolor using choices
    have below (e : A) : T e ≤ R.below t ht :=
      le_below (hT e) _ (by rw [hstem]; exact List.suffix_cons _ _)
    obtain ⟨Q, hQ, hpred⟩ := amalgamate (R.below t ht) A ha T below hstem
    refine ⟨a, Q, hQ.1.trans (below_le _), hQ.2, ?_⟩
    intro P hp
    obtain ⟨e, S, hs, he⟩ := hpred P hp
    obtain ⟨V, hv, hc⟩ := hcolor e S he
    exact ⟨V, hv.trans hs, hc⟩
  have root : good R.stem := by
    by_contra hn
    let C (t : Node) := {e : Entry | good t ∨ ¬ good (e :: t)}
    have hc (t : Node) (ht : t ∈ R.nodes) : C t ∈ U := by
      by_cases hg : good t
      · exact U.mem_of_superset (univ_mem : (univ : Set Entry) ∈ (U : Filter Entry))
          (fun _ _ => Or.inl hg)
      · have hm : {e : Entry | good (e :: t)} ∉ U := fun h => hg (lift t ht h)
        exact U.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hm)
          (fun _ he => Or.inr he)
    let Q := R.prune C hc
    have hQ : Q ≤ R := (prune_pure R C hc).1
    have avoid : ∀ s ∈ Q.nodes, ¬ good s := by
      refine step Q hn ?_
      intro t ht e he hnot
      exact (he.2 t ht.1 e (List.suffix_refl _)).resolve_left hnot
    obtain ⟨T, ht, a, ha⟩ := dense Q hQ
    exact avoid _ (stem_mem ht) ⟨a, T, ht.trans hQ, rfl,
      fun V hv => ⟨V, le_rfl, down hv ha⟩⟩
  obtain ⟨a, Q, hq, hst, hdec⟩ := root
  exact ⟨Q, ⟨hq, hst⟩, a, hdec⟩

end Michael.Ultra.Laver
