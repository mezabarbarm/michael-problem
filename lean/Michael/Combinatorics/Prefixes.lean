module

public import Michael.Combinatorics.Recursion
public import Mathlib.Topology.Compactness.Compact

/-!
# Countably many prefix problems for Lemma 8.4

For each finite specification and each row the possible successful
parameters form an open lower subset of Baire space. The finite
specification stores the set of prefixes of the requested functions.
-/

@[expose] public section

namespace Michael.Ultra

variable {A : Set Rule} {b : B}

/-- Transferring a solution along a surjection of requests. The finite
row must see a weaker delay, the same prefix and a smaller demand. -/
theorem Demand.Solved.transfer {d d' : Demand} {e : Entry} (h : d.Solved b e)
    (G : B → B) (hr : d'.rules ⊆ d.rules) (hN : d'.N = d.N)
    (hl : d'.len = d.len) (hq : ∀ k < e.m, d'.q k ≤ d.q k)
    (im : ∀ g ∈ d'.req, G g ∈ d.req) (onto : ∀ u ∈ d.req, ∃ g ∈ d'.req, G g = u)
    (pref : ∀ g ∈ d'.req, ∀ k < d'.len, G g k = g k)
    (dom : ∀ g ∈ d'.req, ∀ k < e.m, g k ≤ G g k) : d'.Solved b e := by
  obtain ⟨hN', hl', hR, u, hu, hw⟩ := h
  refine ⟨hN.trans_lt hN', hl.trans_lt hl', ?_, u ∘ G, ?_, ?_⟩
  · intro r hmem
    rw [hN]
    exact r.shorten d.hq hq (hR r (hr hmem))
  · intro g hg
    obtain ⟨ht, hp, hb⟩ := hu (G g) (im g hg)
    exact ⟨ht, fun k hk => (hp k (hk.trans_eq hl)).trans (pref g hg k hk),
      fun k => (dom g hg k k.isLt).trans (hb k)⟩
  · intro t ht he
    rw [hN]
    apply shorten_W (hw t ht ?_) d.hq hq
    intro x hx
    obtain ⟨g, hg, rfl⟩ := onto x hx
    exact he g hg

def takeWord (l : ℕ) (g : B) : DigitWord l := fun i => g i.val

def stretch {l : ℕ} (u : DigitWord l) (h : B) : B := fun k =>
  if hk : k < l then u ⟨k, hk⟩ else max (Finset.univ.sup u) (runningMax h k)

theorem stretch_prefix {l : ℕ} (u : DigitWord l) (h : B) (k : ℕ) (hk : k < l) :
    stretch u h k = u ⟨k, hk⟩ := by simp [stretch, hk]

theorem take_stretch {l : ℕ} (u : DigitWord l) (h : B) :
    takeWord l (stretch u h) = u := by
  funext i
  exact stretch_prefix u h i i.isLt

theorem stretch_mono {l : ℕ} {u : DigitWord l} (hu : Monotone u) (h : B) :
    stretch u h ∈ Mon := by
  intro i j hij
  by_cases hj : j < l
  · have hi := lt_of_le_of_lt hij hj
    rw [stretch_prefix u h i hi, stretch_prefix u h j hj]
    exact hu hij
  · by_cases hi : i < l
    · rw [stretch_prefix u h i hi]
      simp only [stretch, dite_eq_right hj]
      exact (Finset.le_sup (f := u) (Finset.mem_univ _)).trans (le_max_left _ _)
    · simp only [stretch, dite_eq_right hi, dite_eq_right hj]
      exact max_le_max le_rfl (runningMax_mem_Mon h hij)

theorem stretch_le {l m : ℕ} (u : DigitWord l) {h h' : B}
    (hsub : ∀ k < m, h' k ≤ h k) {k : ℕ} (hk : k < m) :
    stretch u h' k ≤ stretch u h k := by
  by_cases he : k < l
  · rw [stretch_prefix _ _ _ he, stretch_prefix _ _ _ he]
  · simp only [stretch, dite_eq_right he]
    exact max_le_max le_rfl (runningMax_le fun i hi =>
      (hsub i (lt_of_le_of_lt hi hk)).trans (le_runningMax_of_le h hi))

/-- A finite requirement with only finite words as data. -/
structure Spec (A : Set Rule) where
  rules : Finset Rule
  sub : (rules : Set Rule) ⊆ A
  N : ℕ
  len : ℕ
  words : Finset (DigitWord len)
  mono : ∀ u ∈ words, Monotone u

theorem spec_countable (hc : A.Countable) : Countable (Spec A) := by
  let J := {F : Finset Rule | (F : Set Rule) ⊆ A}
  have hJ : J.Countable := by
    apply ((Set.countable_ofPred_finite_subset hc).preimage Finset.coe_injective).mono
    exact fun F hF => ⟨F.finite_toSet, hF⟩
  have := hJ.to_subtype
  let code : Spec A → J × ℕ × (Σ m, Finset (DigitWord m)) :=
    fun s => (⟨s.rules, s.sub⟩, s.N, ⟨s.len, s.words⟩)
  have inj : Function.Injective code := by
    rintro ⟨R, hr, n, m, W, _⟩ ⟨R', hr', n', m', W', _⟩ he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have hR : R = R' := congrArg Subtype.val h1
    subst R'
    change n = n' at h3
    change (⟨m,W⟩ : Σ j, Finset (DigitWord j)) = ⟨m',W'⟩ at h4
    subst n'
    cases h4
    rfl
  exact inj.countable

noncomputable def Spec.demand (s : Spec A) (h : B) : Demand := by
  classical
  exact {
    rules := s.rules
    N := s.N
    len := s.len
    q := fun k => max k (h k)
    hq := fun _ => le_max_left _ _
    req := s.words.image fun u => stretch u h
    mono := by
      intro g hg
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
      exact stretch_mono (s.mono u hu) h }

theorem Spec.valid (s : Spec A) (h : B) : (s.demand h).Valid A :=
  fun _ hr => s.sub hr

def Spec.openSet (s : Spec A) (b : B) (e : Entry) : Set B :=
  {h | (s.demand h).Solved b e}

theorem Spec.lower_prefix (s : Spec A) (e : Entry) {h h' : B}
    (hsub : ∀ k < e.m, h' k ≤ h k) (hs : h ∈ s.openSet b e) :
    h' ∈ s.openSet b e := by
  classical
  let G := fun g => stretch (takeWord s.len g) h
  refine Demand.Solved.transfer (d := s.demand h) (d' := s.demand h') hs G
    (fun _ hr => hr) rfl rfl (fun k hk => max_le_max le_rfl (hsub k hk)) ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    simp only [G, take_stretch]
    exact Finset.mem_image_of_mem (fun u => stretch u h) hu
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨stretch u h', Finset.mem_image_of_mem (fun u => stretch u h') hu,
      by simp only [G, take_stretch]⟩
  · intro g _ k hk
    exact stretch_prefix _ _ _ hk
  · intro g hg k hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    simp only [G, take_stretch]
    exact stretch_le u hsub hk

theorem Spec.lower (s : Spec A) (b : B) (e : Entry) : IsLowerSet (s.openSet b e) :=
  fun _ _ hsub hs => s.lower_prefix e (fun k _ => hsub k) hs

theorem Spec.isOpen (s : Spec A) (b : B) (e : Entry) : IsOpen (s.openSet b e) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro h hh
  let U (k : Fin e.m) := {x : B | x k.val = h k.val}
  refine ⟨⋂ k, U k, ?_, isOpen_iInter_of_finite (fun k => ?_), ?_⟩
  · intro h' hmem
    exact s.lower_prefix e (fun k hk =>
      le_of_eq (show h' k = h k from Set.mem_iInter.mp hmem ⟨k, hk⟩)) hh
  · change IsOpen ((fun x : B => x k.val) ⁻¹' ({h k.val} : Set ℕ))
    exact (isOpen_discrete _).preimage (continuous_apply k.val)
  · exact Set.mem_iInter.mpr fun _ => rfl

noncomputable def Demand.spec (d : Demand) (hd : d.Valid A) : Spec A := by
  classical
  exact {
    rules := d.rules
    sub := fun r hr => hd r hr
    N := d.N
    len := d.len
    words := d.req.image (takeWord d.len)
    mono := by
      intro u hu
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
      exact fun _ _ h => d.mono g hg h }

def Demand.param (d : Demand) : B :=
  fun k => max (d.q k) (d.req.sup fun g => g k)

theorem Demand.solve_of_mem {d : Demand} (hd : d.Valid A) {e : Entry}
    (hs : d.param ∈ (d.spec hd).openSet b e) : d.Solved b e := by
  classical
  let G := fun g => stretch (takeWord d.len g) d.param
  refine Demand.Solved.transfer (d := (d.spec hd).demand d.param) hs G
    (fun _ hr => hr) rfl rfl (fun k _ => (le_max_left _ _).trans (le_max_right _ _)) ?_ ?_ ?_ ?_
  · intro g hg
    exact Finset.mem_image_of_mem (fun u => stretch u d.param)
      (Finset.mem_image_of_mem (takeWord d.len) hg)
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨g, hg, rfl⟩
  · intro g _ k hk
    exact stretch_prefix _ _ _ hk
  · intro g hg k _
    by_cases hk : k < d.len
    · exact le_of_eq (stretch_prefix (takeWord d.len g) d.param k hk).symm
    · have hle : g k ≤ d.param k :=
        (Finset.le_sup (f := fun g : B => g k) hg).trans (le_max_right _ _)
      simp only [G, stretch, dite_eq_right hk]
      exact (hle.trans (le_runningMax d.param k)).trans (le_max_right _ _)

end Michael.Ultra
