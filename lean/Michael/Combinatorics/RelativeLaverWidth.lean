module

public import Michael.Combinatorics.BooleanFamilies

/-! Arbitrary widths for the relative Laver property. -/

@[expose] public section

open Set Filter

namespace Michael

variable {A C : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra C]

def RelativeLaverBound (j : CompleteLatticeHom A C) (d : ℕ → ℕ) : Prop :=
  ∀ (X : Type) [_inst : Countable X] (E : ℕ → X → A), (∀ i, LocallyFiniteAlphabet (E i)) →
    ∀ y : ℕ → X → C, (∀ i, Partition (y i)) → (∀ i x, y i x ≤ j (E i x)) →
    ∀ p : C, p ≠ ⊥ → ∃ r : C, r ≠ ⊥ ∧ r ≤ p ∧
      ∃ z : ℕ → Finset X → A, (∀ i, Partition (z i)) ∧
        (∀ i F, z i F ≠ ⊥ → F.card ≤ d i) ∧
        ∀ i F, r ⊓ j (z i F) ≤ ⨆ x : ↥F, y i x.val

theorem relativeLaver_iff_bound (j : CompleteLatticeHom A C) :
    RelativeLaver j ↔ RelativeLaverBound j (fun i => i+1) := Iff.rfl

/-- A prefix budget need not be monotone. Minimality of the selected
prefix gives the required width at every original coordinate. -/
theorem width_reindex (d w : ℕ → ℕ) (hd : d 0 = 1)
    (hw : ∀ i, 0 < w i) (ht : Tendsto w atTop atTop) :
    ∃ L k : ℕ → ℕ, ∀ i, i < L (k i) ∧ d (k i) ≤ w i := by
  choose N hN using fun n => eventually_atTop.mp (ht.eventually (eventually_ge_atTop n))
  let L (n : ℕ) := max (n+1) (N (d (n+1)))
  have he : ∀ i, ∃ n, i < L n := fun i =>
    ⟨i,(Nat.lt_succ_self i).trans_le (le_max_left _ _)⟩
  let k (i : ℕ) := Nat.find (he i)
  refine ⟨L,k,fun i => ⟨Nat.find_spec (he i),?_⟩⟩
  by_cases hz : k i = 0
  · rw [hz,hd]
    exact hw i
  · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hlt : n < k i := by omega
    have hi : L n ≤ i := Nat.le_of_not_gt (Nat.find_min (he i) hlt)
    rw [hn]
    exact hN (d (n+1)) i ((le_max_right _ _).trans hi)

variable {X : Type*}

open scoped Classical in
noncomputable def wordDigit (i : ℕ) (t : FiniteWord X) : Finset X :=
  if h : i < t.1 then {t.2 ⟨i,h⟩} else ∅

noncomputable def digitSet (i : ℕ) (F : Finset (FiniteWord X)) : Finset X := by
  classical
  exact F.biUnion (wordDigit i)

theorem card_wordDigit (i : ℕ) (t : FiniteWord X) : (wordDigit i t).card ≤ 1 := by
  classical
  by_cases h : i < t.1 <;> simp [wordDigit,h]

theorem card_digitSet (i : ℕ) (F : Finset (FiniteWord X)) : (digitSet i F).card ≤ F.card := by
  classical
  simpa [digitSet] using Finset.card_biUnion_le_card_mul F (wordDigit i) 1
    (fun t _ => card_wordDigit i t)

theorem mem_digitSet {i n : ℕ} {f : Fin n → X} {F : Finset (FiniteWord X)}
    (h : (⟨n,f⟩ : FiniteWord X) ∈ F) (hi : i < n) : f ⟨i,hi⟩ ∈ digitSet i F := by
  classical
  apply Finset.mem_biUnion.mpr
  exact ⟨⟨n,f⟩,h,by simp [wordDigit,hi]⟩

theorem prefixFamily_bound (j : CompleteLatticeHom A C) (E : ℕ → X → A)
    (y : ℕ → X → C) (h : ∀ i x, y i x ≤ j (E i x)) (n : ℕ) (t : FiniteWord X) :
    prefixFamily y n t ≤ j (prefixFamily E n t) := by
  rw [prefixFamily,prefixFamily,map_familyMap]
  apply familyMap_mono
  intro f
  simp only [tupleFamily,map_iInf]
  exact iInf_mono fun i => h i.val (f i)

theorem prefixFamily_digit (y : ℕ → X → C) {n i : ℕ} (hi : i < n)
    {F : Finset (FiniteWord X)} {t : FiniteWord X} (ht : t ∈ F) :
    prefixFamily y n t ≤ ⨆ x : ↥(digitSet i F), y i x.val := by
  unfold prefixFamily familyMap
  refine iSup_le fun f => iSup_le fun hf => ?_
  subst t
  exact le_iSup_of_le (⟨f ⟨i,hi⟩,mem_digitSet ht hi⟩ : ↥(digitSet i F))
    (iInf_le (fun k : Fin n => y k.val (f k)) (⟨i,hi⟩ : Fin n))

/-- Any available budget with first value one can be converted to
arbitrary positive widths tending to infinity. -/
theorem RelativeLaverBound.width {j : CompleteLatticeHom A C} {d : ℕ → ℕ}
    (h : RelativeLaverBound j d) (hd : d 0 = 1) (w : ℕ → ℕ)
    (hw : ∀ i, 0 < w i) (ht : Tendsto w atTop atTop) : RelativeLaverBound j w := by
  classical
  obtain ⟨L,k,hk⟩ := width_reindex d w hd hw ht
  intro X _ E hE y hy hyE p hp
  obtain ⟨r,hr,hrp,z,hz,hcard,hcap⟩ := h (FiniteWord X)
    (fun n => prefixFamily E (L n)) (fun n => LocallyFiniteAlphabet.prefix hE (L n))
    (fun n => prefixFamily y (L n)) (fun n => Partition.prefix hy (L n))
    (fun n t => prefixFamily_bound j E y hyE (L n) t) p hp
  let z' : ℕ → Finset X → A := fun i => familyMap (digitSet i) (z (k i))
  refine ⟨r,hr,hrp,z',fun i => (hz (k i)).map _,?_,?_⟩
  · intro i F hF
    by_contra hc
    apply hF
    apply bot_unique
    refine iSup_le fun S => iSup_le fun hS => ?_
    by_contra hs
    have hne : z (k i) S ≠ ⊥ := fun he => hs he.le
    have hbound := (card_digitSet i S).trans ((hcard (k i) S hne).trans (hk i).2)
    exact hc (hS ▸ hbound)
  · intro i F
    change r ⊓ j (familyMap (digitSet i) (z (k i)) F) ≤ _
    simp only [familyMap,_root_.map_iSup,inf_iSup_eq]
    refine iSup_le fun S => iSup_le fun hS => ?_
    apply (hcap (k i) S).trans
    apply iSup_le
    intro t
    have hval := prefixFamily_digit y (hk i).1 t.property
    rw [← hS]
    exact hval

theorem RelativeLaver.width {j : CompleteLatticeHom A C} (h : RelativeLaver j)
    (w : ℕ → ℕ) (hw : ∀ i, 0 < w i) (ht : Tendsto w atTop atTop) :
    RelativeLaverBound j w :=
  RelativeLaverBound.width h rfl w hw ht

end Michael
