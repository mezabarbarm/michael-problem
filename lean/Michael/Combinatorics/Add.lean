module

public import Michael.Combinatorics.Cross
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card

/-!
# The finite extension step for the ultrafilter invariant (§8)

A rule is either a set in the family or a selector test. The abstraction
also permits any rule that weakens when the delay and cutoff decrease
and only examines the delay on the finite row.
A finite list of functions can be replaced by its range because the
designated words may repeat. A choice for the range can be repeated in
every position of the list, and the invariant for lists applies to an
enumeration without repetition of each finite range.
-/

@[expose] public section

namespace Michael.Ultra

abbrev DigitWord (m : ℕ) := Fin m → ℕ

/-- An element of the countable index set Ω. -/
structure Entry where
  m : ℕ
  pos : 0 < m
  L : Finset (DigitWord m)
  ne : L.Nonempty
  mono : ∀ t ∈ L, Monotone t

structure Selector where
  pick : ∀ e : Entry, Finset (DigitWord e.m)
  sub : ∀ e, pick e ⊆ e.L
  bound : ∃ p : ℕ, ∀ e, (pick e).card < p

structure Rule where
  holds : B → ℕ → Entry → Prop
  shorten : ∀ {q q' : B} {N : ℕ} {e : Entry}, q ∈ BPlus →
    (∀ k < e.m, q' k ≤ q k) → holds q N e → holds q' N e
  weaken : ∀ {q q' : B} {N N' : ℕ} {e : Entry}, q' ≤ q → N' ≤ N →
    holds q N e → holds q' N' e

def cell (D : Set Entry) : Rule where
  holds _ _ e := e ∈ D
  shorten _ _ h := h
  weaken _ _ h := h

theorem shorten_W {q q' f : B} {N m : ℕ} {t : DigitWord m} (h : W t f q N)
    (hq : q ∈ BPlus) (hle : ∀ k < m, q' k ≤ q k) : W t f q' N := by
  obtain ⟨n, hn, hl, hw⟩ := h
  have he := hle n (lt_of_le_of_lt (hq n) hl)
  exact ⟨n, hn, lt_of_le_of_lt he hl, fun k hk hq' => hw k hk (hq'.trans he)⟩

def selected (S : Selector) (f : B) : Rule where
  holds q N e := ∀ t ∈ S.pick e, W t f q N
  shorten hq hle h t ht := shorten_W (h t ht) hq hle
  weaken hq hN h t ht := (h t ht).mono hN hq (fun _ _ => le_rfl)

structure Demand where
  rules : Finset Rule
  N : ℕ
  len : ℕ
  q : B
  hq : q ∈ BPlus
  req : Finset B
  mono : ∀ g ∈ req, g ∈ Mon

def Demand.Valid (d : Demand) (A : Set Rule) : Prop :=
  ∀ r ∈ d.rules, r ∈ A

/-- The length, chosen, demand and extra clauses of the invariant. -/
def Demand.Solved (d : Demand) (b : B) (e : Entry) : Prop :=
  d.N < e.m ∧ d.len < e.m ∧
  (∀ r ∈ d.rules, r.holds d.q d.N e) ∧
  ∃ u : B → DigitWord e.m,
    (∀ g ∈ d.req, u g ∈ e.L ∧
      (∀ k : Fin e.m, k.val < d.len → u g k = g k.val) ∧
      ∀ k : Fin e.m, g k.val ≤ u g k) ∧
    ∀ t ∈ e.L, (∀ g ∈ d.req, t ≠ u g) → W t b d.q d.N

/-- A common witness for a family, as in the countable stage of §8. -/
def Uniform (A : Set Rule) (b : B) : Prop :=
  ∀ d : Demand, d.Valid A → ∃ e, d.Solved b e

variable {A : Set Rule} {b : B} {p : ℕ}

theorem Uniform.mono {b' : B} (h : Uniform A b) (hbb' : LeStar b b') :
    Uniform A b' := by
  intro d hd
  obtain ⟨n, hn⟩ := hbb'
  obtain ⟨e, hm, hl, hR, u, hu, hw⟩ := h {d with N := max n d.N} hd
  exact ⟨e, lt_of_le_of_lt (le_max_right _ _) hm, hl,
    fun r hr => r.weaken le_rfl (le_max_right _ _) (hR r hr), u, hu,
    fun t ht he => (hw t ht he).mono (le_max_right _ _) le_rfl
      (fun k hk => hn k ((le_max_left _ _).trans hk))⟩

/-- For distinct failure indices no word of the common row can fail both tests. -/
def Separated (d : Fin p → Demand) (f : Fin p → B) (e : Entry) : Prop :=
  ∀ i j, i ≠ j → ∀ t ∈ e.L, ¬ W t (f i) (d i).q (d i).N →
    W t (f j) (d j).q (d j).N

/-- Combine all requests, apply the old invariant once and split the
solution back into the individual solutions. -/
theorem simultaneous (h : Uniform A b) (D : Fin p → B → Demand)
    (hd : ∀ i f, f ∈ MonPlus → LeStar b f → (D i f).Valid A) :
    ∃ (f : Fin p → B) (e : Entry),
      (∀ i, f i ∈ MonPlus ∧ LeStar b (f i) ∧ (D i (f i)).Solved (f i) e) ∧
      Separated (fun i => D i (f i)) f e := by
  classical
  obtain ⟨f, hf₀, hc₀⟩ := cross (Finset.univ : Finset (Fin p)) b
    (fun i u => (D i u).req) (fun i u => (D i u).q) (fun i u => (D i u).N)
  let d (i : Fin p) := D i (f i)
  have hf (i : Fin p) := hf₀ i (Finset.mem_univ _)
  have cert (i j : Fin p) (g : B) :
      ∃ n, i ≠ j → g ∈ (d j).req → (d i).N ≤ n ∧
        ∀ k, n ≤ k → k ≤ (d i).q n → g k ≤ f i k := by
    by_cases he : i ≠ j ∧ g ∈ (d j).req
    · obtain ⟨n, hn, ht⟩ := hc₀ i (Finset.mem_univ _) j (Finset.mem_univ _) he.1 g he.2
      exact ⟨n, fun _ _ => ⟨hn, ht⟩⟩
    · exact ⟨0, fun hne hg => (he ⟨hne, hg⟩).elim⟩
  choose n hn using cert
  let right (i j : Fin p) (g : B) := (d i).q (n i j g)
  let J (i j : Fin p) := (d j).req.sup (right i j)
  let len := (Finset.univ.sup fun i => (d i).len) +
    (Finset.univ.sup fun i => Finset.univ.sup (J i)) + 1
  have len_ge (i : Fin p) : (d i).len ≤ len := by
    have hle := Finset.le_sup (f := fun i => (d i).len) (Finset.mem_univ i)
    exact hle.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _))
  have in_prefix (i j : Fin p) (g : B) (hg : g ∈ (d j).req) :
      right i j g < len := by
    have hle : right i j g ≤ Finset.univ.sup (fun i => Finset.univ.sup (J i)) :=
      Finset.le_sup_of_le (Finset.mem_univ i)
        (Finset.le_sup_of_le (Finset.mem_univ j) (Finset.le_sup (f := right i j) hg))
    exact Nat.lt_succ_of_le (hle.trans (Nat.le_add_left _ _))
  have hle (i : Fin p) : ∃ m, ∀ k ≥ m, b k ≤ f i k := (hf i).2
  choose m hm using hle
  let N := Finset.univ.sup fun i => max (d i).N (m i)
  have hcut (i : Fin p) : max (d i).N (m i) ≤ N :=
    Finset.le_sup (f := fun j => max (d j).N (m j)) (Finset.mem_univ i)
  let q : B := fun k => max k (Finset.univ.sup fun i => (d i).q k)
  have hq (i : Fin p) : (d i).q ≤ q :=
    fun k => (Finset.le_sup (f := fun j => (d j).q k) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  let all : Demand := {
    rules := Finset.univ.biUnion fun i => (d i).rules
    N := N
    len := len
    q := q
    hq := fun _ => le_max_left _ _
    req := Finset.univ.biUnion fun i => (d i).req
    mono := by
      intro g hg
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
      exact (d i).mono g hi }
  have hvalid : all.Valid A := by
    intro r hr
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hr
    exact hd i _ (hf i).1 (hf i).2 r hi
  obtain ⟨e, hN, hlen, hR, u, hu, extra⟩ := h all hvalid
  have in_all (i : Fin p) (g : B) (hg : g ∈ (d i).req) : g ∈ all.req :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hg⟩
  have good (i j : Fin p) (hne : i ≠ j) (g : B) (hg : g ∈ (d j).req) :
      W (u g) (f i) (d i).q (d i).N := by
    obtain ⟨hstart, ht⟩ := hn i j g hne hg
    have hlast : (d i).q (n i j g) < len := in_prefix i j g hg
    refine ⟨n i j g, hstart, lt_trans hlast hlen, ?_⟩
    intro k hk hkj
    rw [(hu g (in_all j g hg)).2.1 _ (lt_of_le_of_lt hkj hlast)]
    exact ht k hk hkj
  have designated (i : Fin p) (t : DigitWord e.m) (ht : t ∈ e.L)
      (bad : ¬ W t (f i) (d i).q (d i).N) :
      ∃ g ∈ (d i).req, t = u g := by
    by_contra he
    apply bad
    refine W.mono (extra t ht ?_) ((le_max_left _ _).trans (hcut i)) (hq i)
      (fun k hk => hm i k ((le_max_right _ _).trans ((hcut i).trans hk)))
    intro g hg heq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hg
    by_cases hij : i = j
    · subst j
      exact he ⟨g, hj, heq⟩
    · exact bad (heq.symm ▸ good i j hij g hj)
  refine ⟨f, e, ?_, ?_⟩
  · intro i
    have hi := (le_max_left _ _).trans (hcut i)
    refine ⟨(hf i).1, (hf i).2, lt_of_le_of_lt hi hN, lt_of_le_of_lt (len_ge i) hlen,
      ?_, u, ?_, ?_⟩
    · intro r hr
      exact r.weaken (hq i) hi (hR r (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hr⟩))
    · intro g hg
      obtain ⟨hL, hpref, hdom⟩ := hu g (in_all i g hg)
      exact ⟨hL, fun k hk => hpref k (lt_of_lt_of_le hk (len_ge i)), hdom⟩
    · intro t ht he
      by_contra bad
      obtain ⟨g, hg, heq⟩ := designated i t ht bad
      exact he g hg heq
  · intro i j hij t ht bad
    obtain ⟨g, hg, rfl⟩ := designated i t ht bad
    exact good j i (Ne.symm hij) g hg

/-- The selector cannot meet every bad set since the bad sets are disjoint. -/
theorem Separated.selector {d : Fin p → Demand} {f : Fin p → B} {e : Entry}
    (h : Separated d f e) (S : Selector) (hc : (S.pick e).card < p) :
    ∃ i, (selected S (f i)).holds (d i).q (d i).N e := by
  by_contra he
  have bad (i : Fin p) : ∃ t ∈ S.pick e, ¬ W t (f i) (d i).q (d i).N := by
    by_contra hn
    apply he
    refine ⟨i, ?_⟩
    intro t ht
    by_contra hb
    exact hn ⟨t, ht, hb⟩
  choose t ht hb using bad
  let u : Fin p → ↥(S.pick e) := fun i => ⟨t i, ht i⟩
  have inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have eq : t i = t j := congrArg Subtype.val hij
    exact hb j (eq ▸ h i j hne _ (S.sub e (ht i)) (hb i))
  have hcard := Fintype.card_le_of_injective u inj
  exact hc.not_ge (by simpa using hcard)


/-- A common formulation of the two cases of Lemma `add`. -/
theorem Uniform.adjoin (h : Uniform A b) (r : Fin p → B → Rule)
    (pick : ∀ (d : Fin p → Demand) (f : Fin p → B) (e : Entry), Separated d f e →
      ∃ i, (r i (f i)).holds (d i).q (d i).N e) :
    ∃ i f, f ∈ MonPlus ∧ LeStar b f ∧ Uniform (insert (r i f) A) f := by
  classical
  by_contra no
  have failure (i : Fin p) (f : B) :
      ∃ d : Demand, f ∈ MonPlus → LeStar b f →
        d.Valid A ∧ ∀ e, d.Solved f e → ¬ (r i f).holds d.q d.N e := by
    by_cases ok : f ∈ MonPlus ∧ LeStar b f
    · by_contra hn
      apply no
      refine ⟨i, f, ok.1, ok.2, ?_⟩
      intro d hd
      by_contra he
      apply hn
      refine ⟨{d with rules := d.rules.erase (r i f)}, fun _ _ => ⟨?_, ?_⟩⟩
      · intro t ht
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ht
        exact (Set.mem_insert_iff.mp (hd t hm)).resolve_left hne
      · rintro e ⟨hN, hl, hR, hu⟩ hnew
        apply he
        refine ⟨e, hN, hl, ?_, hu⟩
        intro t ht
        by_cases eq : t = r i f
        · exact eq.symm ▸ hnew
        · exact hR t (Finset.mem_erase.mpr ⟨eq, ht⟩)
    · let empty : Demand :=
        ⟨∅, 0, 0, id, fun _ => le_rfl, ∅, fun _ hg => (Finset.notMem_empty _ hg).elim⟩
      exact ⟨empty, fun hf hbf => (ok ⟨hf, hbf⟩).elim⟩
  choose D hD using failure
  obtain ⟨f, e, hf, hs⟩ := simultaneous h D (fun i g hm hb => (hD i g hm hb).1)
  obtain ⟨i, hi⟩ := pick (fun i => D i (f i)) f e hs
  exact (hD i _ (hf i).1 (hf i).2.1).2 e (hf i).2.2 hi

/-- Lemma `add`, selector case. -/
theorem Uniform.addSelector (h : Uniform A b) (S : Selector) :
    ∃ f ∈ MonPlus, LeStar b f ∧ Uniform (insert (selected S f) A) f := by
  obtain ⟨n, hn⟩ := S.bound
  obtain ⟨_, f, hf⟩ := h.adjoin (fun (_ : Fin n) g => selected S g)
    (fun _ _ e hs => hs.selector S (hn e))
  exact ⟨f, hf⟩

/-- Lemma `add`, partition case. A finite cover suffices. -/
theorem Uniform.addPartition (h : Uniform A b) (D : Fin p → Set Entry)
    (hD : ∀ e, ∃ i, e ∈ D i) :
    ∃ i f, f ∈ MonPlus ∧ LeStar b f ∧ Uniform (insert (cell (D i)) A) f :=
  h.adjoin (fun i _ => cell (D i)) (fun _ _ e _ => hD e)

/-- Starting point for the recursion. The zero word may always be added,
even for a nonempty list of requests, since it passes the extra test. -/
theorem initial : Uniform ∅ id := by
  classical
  intro d hd
  let m := max d.len (d.q d.N) + 1
  have hl : d.len < m := Nat.lt_succ_of_le (le_max_left _ _)
  have hq : d.q d.N < m := Nat.lt_succ_of_le (le_max_right _ _)
  have hN := lt_of_le_of_lt (d.hq d.N) hq
  let u : B → DigitWord m := fun g k => g k.val
  let zero : DigitWord m := fun _ => 0
  let L := insert zero (d.req.image u)
  have mono : ∀ t ∈ L, Monotone t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hmem
    · exact fun _ _ _ => le_rfl
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hmem
      exact fun _ _ h => d.mono g hg h
  let e : Entry := ⟨m, Nat.zero_lt_succ _, L, ⟨zero, Finset.mem_insert_self _ _⟩, mono⟩
  refine ⟨e, hN, hl, fun r hr => (hd r hr).elim, u, ?_, ?_⟩
  · intro g hg
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem u hg),
      fun _ _ => rfl, fun _ => le_rfl⟩
  · intro t ht he
    rcases Finset.mem_insert.mp ht with eq | hmem
    · subst t
      exact ⟨d.N, le_rfl, hq, fun _ _ _ => Nat.zero_le _⟩
    · obtain ⟨g, hg, hgt⟩ := Finset.mem_image.mp hmem
      exact (he g hg hgt.symm).elim


/-- The invariant before taking a common bound for all finite requirements. -/
def Invariant (A : Set Rule) : Prop :=
  ∀ F : Finset Rule, (F : Set Rule) ⊆ A →
    ∃ b ∈ MonPlus, ∀ d : Demand, d.rules = F → ∃ e, d.Solved b e

theorem Uniform.invariant (h : Uniform A b) (hb : b ∈ MonPlus) : Invariant A := by
  intro F hF
  refine ⟨b, hb, fun d he => h d ?_⟩
  intro r hr
  exact hF (show r ∈ F from he ▸ hr)

theorem Invariant.iUnion {ι : Type*} [Nonempty ι] {S : ι → Set Rule}
    (h : ∀ i, Invariant (S i)) (hd : ∀ i j, ∃ k, S i ⊆ S k ∧ S j ⊆ S k) :
    Invariant (⋃ i, S i) := by
  classical
  have sub (F : Finset Rule) (hF : (F : Set Rule) ⊆ ⋃ i, S i) :
      ∃ i, (F : Set Rule) ⊆ S i := by
    induction F using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | @insert r F _ ih =>
      obtain ⟨i, hi⟩ := ih (fun t ht => hF (Finset.mem_insert_of_mem ht))
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hF (Finset.mem_insert_self r F))
      obtain ⟨k, hik, hjk⟩ := hd i j
      refine ⟨k, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hjk hj
      · exact hik (hi ht')
  intro F hF
  obtain ⟨i, hi⟩ := sub F hF
  exact h i F hi

/-- The finite requirements of a countable family admit a common witness. -/
theorem Invariant.uniform (h : Invariant A) (hc : A.Countable) :
    ∃ b ∈ MonPlus, Uniform A b := by
  let J := {F : Finset Rule | (F : Set Rule) ⊆ A}
  have hJ : J.Countable := by
    apply ((Set.countable_ofPred_finite_subset hc).preimage Finset.coe_injective).mono
    exact fun F hF => ⟨F.finite_toSet, hF⟩
  have := hJ.to_subtype
  have rel (F : J) : ∃ b ∈ MonPlus, Uniform (F.val : Set Rule) b := by
    obtain ⟨g, hg, hsol⟩ := h F.val F.property
    refine ⟨g, hg, ?_⟩
    intro d hd
    obtain ⟨e, hN, hl, hR, hu⟩ := hsol {d with rules := F.val} rfl
    exact ⟨e, hN, hl, fun r hr => hR r (hd r hr), hu⟩
  choose f _ hf using rel
  obtain ⟨g, hg, hfg⟩ := (BddStar.of_countable (Set.countable_range f)).exists_MonPlus
  refine ⟨g, hg, ?_⟩
  intro d hd
  let j : J := ⟨d.rules, fun r hr => hd r hr⟩
  exact (hf j).mono (hfg _ (Set.mem_range_self j)) d (fun _ hr => hr)

/-- The selector step in the original countable-family formulation. -/
theorem Invariant.addSelector (h : Invariant A) (hc : A.Countable) (S : Selector) :
    ∃ f ∈ MonPlus, Invariant (insert (selected S f) A) := by
  obtain ⟨_, _, hu⟩ := h.uniform hc
  obtain ⟨f, hf, _, ha⟩ := hu.addSelector S
  exact ⟨f, hf, ha.invariant hf⟩

/-- The partition step in the original countable-family formulation. -/
theorem Invariant.addPartition (h : Invariant A) (hc : A.Countable)
    (D : Fin p → Set Entry) (hD : ∀ e, ∃ i, e ∈ D i) :
    ∃ i, Invariant (insert (cell (D i)) A) := by
  obtain ⟨_, _, hu⟩ := h.uniform hc
  obtain ⟨i, _, hf, _, ha⟩ := hu.addPartition D hD
  exact ⟨i, ha.invariant hf⟩

end Michael.Ultra
