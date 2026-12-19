module

public import Michael.Combinatorics.Ultrafilter

/-!
# The tree forcing of §9

Nodes store the newest row first. Thus extension means suffix in Lean.
We store the part of the tree at and above its stem. The proper initial
segments of the stem are uniquely determined and suppressed. The order is
inclusion of these sets of nodes. The stem can move down the tree.
-/

@[expose] public section

open Set Filter Cardinal

namespace Michael.Ultra

abbrev Node := List Entry

structure Laver (U : Ultrafilter Entry) where
  nodes : Set Node
  stem : Node
  root : stem ∈ nodes
  over : ∀ s ∈ nodes, stem <:+ s
  closed : ∀ {s t}, s ∈ nodes → stem <:+ t → t <:+ s → t ∈ nodes
  increasing : ∀ s ∈ nodes, s.Pairwise (fun x y => y.m < x.m)
  split : ∀ s ∈ nodes, {e : Entry | e :: s ∈ nodes} ∈ U

namespace Laver

variable {U : Ultrafilter Entry} {P Q R : Laver U} {s t : Node}

theorem nodes_injective : Function.Injective (nodes (U := U)) := by
  rintro ⟨A, s, hs, ho, _⟩ ⟨B, t, ht, ht', _⟩ h
  change A = B at h
  subst B
  have eq := (ho t ht).eq_of_length_le (ht' s hs).length_le
  subst t
  rfl

instance : PartialOrder (Laver U) := PartialOrder.lift nodes nodes_injective

theorem le_iff : P ≤ Q ↔ P.nodes ⊆ Q.nodes := Iff.rfl

theorem stem_mem (h : Q ≤ R) : Q.stem ∈ R.nodes := le_iff.mp h Q.root

theorem stem_suffix (h : Q ≤ R) : R.stem <:+ Q.stem := R.over _ (stem_mem h)

def Pure (Q R : Laver U) : Prop := Q ≤ R ∧ Q.stem = R.stem

theorem Pure.refl (R : Laver U) : Pure R R := ⟨le_rfl, rfl⟩

theorem Pure.trans (h : Pure P Q) (h' : Pure Q R) : Pure P R :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem top_exists (hU : HasProperties U) : ∃ T : Laver U, ∀ R, R ≤ T := by
  classical
  let A := {s : Node | s.Pairwise (fun x y => y.m < x.m)}
  have split (s : Node) (hs : s ∈ A) : {e : Entry | e :: s ∈ A} ∈ U := by
    apply U.mem_of_superset (hU.lengths (s.toFinset.sup Entry.m))
    intro e he
    exact List.pairwise_cons.mpr ⟨fun y hy =>
      lt_of_le_of_lt (Finset.le_sup (f := Entry.m) (List.mem_toFinset.mpr hy)) he, hs⟩
  let T : Laver U := ⟨A, [], by simp [A], fun _ _ => List.nil_suffix,
    fun hs _ ht => List.Pairwise.sublist ht.sublist hs, fun _ hs => hs, split⟩
  exact ⟨T, fun R => le_iff.mpr fun s hs => R.increasing s hs⟩

/-- Restrict to a node above the stem. -/
def below (R : Laver U) (s : Node) (hs : s ∈ R.nodes) : Laver U where
  nodes := {t | t ∈ R.nodes ∧ s <:+ t}
  stem := s
  root := ⟨hs, List.suffix_refl _⟩
  over _ h := h.2
  closed h ht hts := ⟨R.closed h.1 ((R.over _ hs).trans ht) hts, ht⟩
  increasing t ht := R.increasing t ht.1
  split t ht := U.mem_of_superset (R.split t ht.1) fun e he =>
    ⟨he, ht.2.trans (List.suffix_cons e t)⟩

theorem below_le (hs : s ∈ R.nodes) : R.below s hs ≤ R :=
  le_iff.mpr fun _ ht => ht.1

theorem le_below (h : Q ≤ R) (hs : s ∈ R.nodes) (h' : s <:+ Q.stem) :
    Q ≤ R.below s hs :=
  le_iff.mpr fun t ht => ⟨le_iff.mp h ht, h'.trans (Q.over t ht)⟩

theorem pure_below (h : Q ≤ R) :
    Pure Q (R.below Q.stem (stem_mem h)) :=
  ⟨le_below h _ (List.suffix_refl _), rfl⟩

theorem pair (h : P.stem = Q.stem) : ∃ R, Pure R P ∧ Pure R Q := by
  let R : Laver U := {
    nodes := P.nodes ∩ Q.nodes
    stem := P.stem
    root := ⟨P.root, h.symm ▸ Q.root⟩
    over := fun s hs => P.over s hs.1
    closed := fun hs ht hts => ⟨P.closed hs.1 ht hts, Q.closed hs.2 (h ▸ ht) hts⟩
    increasing := fun s hs => P.increasing s hs.1
    split := fun s hs => U.inter_mem (P.split s hs.1) (Q.split s hs.2) }
  exact ⟨R, ⟨le_iff.mpr fun _ hx => hx.1, rfl⟩, ⟨le_iff.mpr fun _ hx => hx.2, h⟩⟩

/-- Every finite family with a common stem has a common pure refinement. -/
theorem centered (R : Laver U) (F : Finset (Laver U))
    (hF : ∀ P ∈ F, P.stem = R.stem) :
    ∃ Q, Pure Q R ∧ ∀ P ∈ F, Pure Q P := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨R, Pure.refl _, by simp⟩
  | @insert P F _ ih =>
    obtain ⟨Q, hQ, hf⟩ := ih (fun T ht => hF T (Finset.mem_insert_of_mem ht))
    obtain ⟨T, hT, hP⟩ := pair (hQ.2.trans (hF P (Finset.mem_insert_self _ _)).symm)
    refine ⟨T, hT.trans hQ, ?_⟩
    intro S hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hP
    · exact hT.trans (hf S hs')

/-- A countable cover by centered families, indexed by the stems. -/
theorem sigma_centered (U : Ultrafilter Entry) :
    ∃ C : ℕ → Set (Laver U), (∀ R, ∃ i, R ∈ C i) ∧
      ∀ i (F : Finset (Laver U)), F.Nonempty → (↑F : Set (Laver U)) ⊆ C i →
        ∃ Q, ∀ P ∈ F, Q ≤ P := by
  obtain ⟨f, hf⟩ := exists_surjective_nat Node
  refine ⟨fun i => {R | R.stem = f i}, ?_, ?_⟩
  · intro R
    obtain ⟨i, hi⟩ := hf R.stem
    exact ⟨i, hi.symm⟩
  · intro i F hne hs
    obtain ⟨R, hR⟩ := hne
    have hstem (P : Laver U) (hp : P ∈ F) : P.stem = f i := hs hp
    obtain ⟨Q, _, hQ⟩ := centered R F (fun P hp => (hstem P hp).trans (hstem R hR).symm)
    exact ⟨Q, fun P hp => (hQ P hp).1⟩

/-- The countable chain condition, stated using incompatibility. -/
theorem ccc (A : Set (Laver U))
    (h : ∀ P ∈ A, ∀ Q ∈ A, P ≠ Q → ¬ ∃ R, R ≤ P ∧ R ≤ Q) : A.Countable := by
  have inj : Set.InjOn stem A := by
    intro P hp Q hq he
    by_contra hne
    obtain ⟨R, hP, hQ⟩ := pair he
    exact h P hp Q hq hne ⟨R, hP.1, hQ.1⟩
  exact Set.MapsTo.countable_of_injOn (t := Set.univ) (fun _ _ => Set.mem_univ _) inj
    (Set.to_countable _)

theorem size_le (U : Ultrafilter Entry) : #(Laver U) ≤ 𝔠 := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Node
  have enc : Function.Injective (fun P : Laver U => f '' P.nodes) :=
    (Set.image_injective.mpr hf).comp nodes_injective
  exact (Cardinal.mk_le_of_injective enc).trans_eq Cardinal.mk_set_nat

/-- Follow any prescribed ultrafilter-large choices of outgoing edges. -/
def prune (R : Laver U) (C : Node → Set Entry) (hc : ∀ s ∈ R.nodes, C s ∈ U) :
    Laver U where
  stem := R.stem
  nodes := {s | s ∈ R.nodes ∧ ∀ t ∈ R.nodes, ∀ e, e :: t <:+ s → e ∈ C t}
  root := by
    refine ⟨R.root, ?_⟩
    intro t ht e he
    have h := (R.over t ht).length_le
    have h' := he.length_le
    simp only [List.length_cons] at h'
    omega
  over s hs := R.over s hs.1
  closed hs ht hts :=
    ⟨R.closed hs.1 ht hts, fun _ hu e he => hs.2 _ hu e (he.trans hts)⟩
  increasing s hs := R.increasing s hs.1
  split s hs := by
    apply U.mem_of_superset (U.inter_mem (R.split s hs.1) (hc s hs.1))
    intro e he
    refine ⟨he.1, ?_⟩
    intro t ht u hu
    rcases List.suffix_cons_iff.mp hu with heq | hpre
    · obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact he.2
    · exact hs.2 t ht u hpre

theorem prune_pure (R : Laver U) (C : Node → Set Entry) (hc : ∀ s ∈ R.nodes, C s ∈ U) :
    Pure (R.prune C hc) R := ⟨le_iff.mpr fun _ ht => ht.1, rfl⟩

theorem step {p : Node → Prop} (R : Laver U) (root : p R.stem)
    (succ : ∀ t ∈ R.nodes, ∀ e, e :: t ∈ R.nodes → p t → p (e :: t)) :
    ∀ s ∈ R.nodes, p s := by
  intro s hs
  induction s with
  | nil =>
    have he : R.stem = [] := (R.over _ hs).eq_of_length_le (Nat.zero_le _)
    exact he ▸ root
  | cons e t ih =>
    rcases List.suffix_cons_iff.mp (R.over _ hs) with he | hpre
    · exact he ▸ root
    · have ht := R.closed hs hpre (List.suffix_cons e t)
      exact succ t ht e hs (ih ht)

end Laver
end Michael.Ultra
