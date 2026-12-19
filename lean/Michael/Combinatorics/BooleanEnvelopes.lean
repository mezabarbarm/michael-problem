module

public import Michael.Combinatorics.RelativeLaverWidth

/-! Finite envelopes for Boolean alphabets and complete homomorphisms. -/

@[expose] public section

open Set

namespace Michael

variable {A D C : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra D]
  [CompleteBooleanAlgebra C] {X : Type*}

theorem Partition.hom {v : X → A} (hv : Partition v) (j : CompleteLatticeHom A D) :
    Partition (fun x => j (v x)) := by
  refine ⟨by rw [← map_iSup,hv.1,map_top],?_⟩
  intro x y h
  rw [← map_inf,hv.2 x y h,map_bot]

theorem LocallyFiniteAlphabet.hom {v : X → A} (hv : LocallyFiniteAlphabet v)
    (j : CompleteLatticeHom A D) : LocallyFiniteAlphabet (fun x => j (v x)) := by
  refine ⟨by rw [← map_iSup,hv.1,map_top],?_⟩
  simpa only [map_iSup,map_iInf,map_compl',map_top] using congrArg j hv.2

/-- A locally finite Boolean set has a partition of finite envelopes.
The indices of the original maximal antichain are eliminated by a
pushforward to finite subsets of the alphabet. -/
theorem finite_envelope (E : X → A) (hE : LocallyFiniteAlphabet E) :
    ∃ u : Finset X → A, Partition u ∧ ∀ F, u F ≤ finiteBound E F := by
  obtain ⟨I,v,f,hv,hf⟩ := BooleanValued.exists_partition_of_iSup (finiteBound E)
  have hpart : Partition v := ⟨hv.2.trans hE.2,hv.1⟩
  refine ⟨familyMap f v,hpart.map f,fun F => ?_⟩
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact hi ▸ hf i

noncomputable def homSupport (k : CompleteLatticeHom D C) (r : C) : D :=
  (⨆ d : D, ⨆ _ : r ⊓ k d = ⊥, d)ᶜ

theorem le_homSupport (k : CompleteLatticeHom D C) (r : C) : r ≤ k (homSupport k r) := by
  rw [homSupport,map_compl']
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  simp only [map_iSup,inf_iSup_eq]
  apply bot_unique
  exact iSup_le fun d => iSup_le fun hd => hd.le

theorem homSupport_ne_bot (k : CompleteLatticeHom D C) {r : C} (hr : r ≠ ⊥) :
    homSupport k r ≠ ⊥ := by
  intro h
  have hh := le_homSupport k r
  rw [h,map_bot] at hh
  exact hr (bot_unique hh)

theorem homSupport_compatible (k : CompleteLatticeHom D C) (r : C)
    {d : D} (hd : d ≠ ⊥) (hs : d ≤ homSupport k r) : r ⊓ k d ≠ ⊥ := by
  intro h
  have he : d ≤ ⨆ d' : D, ⨆ _ : r ⊓ k d' = ⊥, d' :=
    le_iSup_of_le d (le_iSup_of_le h le_rfl)
  exact hd (bot_unique ((le_inf he hs).trans_eq inf_compl_eq_bot))

/-- The old finite alphabet of subsets of a finite envelope. -/
noncomputable def subsetAlphabet (u : Finset X → A) (d : ℕ) (H : Finset X) : A :=
  ⨆ G : Finset X, ⨆ _ : H ⊆ G ∧ H.card ≤ d, u G

theorem subsetAlphabet_finite (u : Finset X → A) (hu : Partition u) (d : ℕ) :
    LocallyFiniteAlphabet (subsetAlphabet u d) := by
  classical
  constructor
  · apply top_unique
    rw [← hu.1]
    exact iSup_le fun G => le_iSup_of_le ∅
      (le_iSup_of_le G (le_iSup_of_le ⟨Finset.empty_subset _,by simp⟩ le_rfl))
  · apply top_unique
    rw [← hu.1]
    refine iSup_le fun G => le_iSup_of_le G.powerset ?_
    refine le_iInf fun H => le_iInf fun hH => ?_
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    simp only [subsetAlphabet,inf_iSup_eq]
    apply bot_unique
    refine iSup_le fun F => iSup_le fun hF => ?_
    have hGF : G ≠ F := by
      rintro rfl
      exact hH (Finset.mem_powerset.mpr hF.1)
    exact (hu.2 G F hGF).le

/-- Intersect a named finite set with a named old envelope. -/
noncomputable def intersectNames (j : CompleteLatticeHom A D)
    (u : Finset X → A) (z : Finset X → D) : Finset X → D := by
  classical
  exact familyMap (fun p : Finset X × Finset X => p.1 ∩ p.2)
    (familyProd z (fun G => j (u G)))

theorem intersectNames_partition (j : CompleteLatticeHom A D)
    {u : Finset X → A} {z : Finset X → D} (hu : Partition u) (hz : Partition z) :
    Partition (intersectNames j u z) := by
  classical
  exact (hz.prod (hu.hom j)).map _

theorem intersectNames_small (j : CompleteLatticeHom A D)
    (u : Finset X → A) (z : Finset X → D) (d : ℕ)
    (hz : ∀ F,z F ≠ ⊥ → F.card ≤ d) (H : Finset X)
    (hH : intersectNames j u z H ≠ ⊥) : H.card ≤ d := by
  classical
  by_contra h
  apply hH
  apply bot_unique
  refine iSup_le fun p => iSup_le fun hp => ?_
  by_cases he : z p.1 = ⊥
  · simp [familyProd,he]
  · have hc := (Finset.card_le_card (Finset.inter_subset_left : p.1 ∩ p.2 ⊆ p.1)).trans (hz p.1 he)
    exact (h (hp ▸ hc)).elim

theorem intersectNames_belongs (j : CompleteLatticeHom A D)
    (u : Finset X → A) (z : Finset X → D) (d : ℕ)
    (hz : ∀ F,z F ≠ ⊥ → F.card ≤ d) (H : Finset X) :
    intersectNames j u z H ≤ j (subsetAlphabet u d H) := by
  classical
  refine iSup_le fun p => iSup_le fun hp => ?_
  by_cases he : z p.1 = ⊥
  · simp [familyProd,he]
  · have hc : H.card ≤ d := hp ▸
      (Finset.card_le_card (Finset.inter_subset_left : p.1 ∩ p.2 ⊆ p.1)).trans (hz p.1 he)
    exact inf_le_right.trans (OrderHomClass.mono j
      (le_iSup_of_le p.2 (le_iSup_of_le ⟨hp ▸ Finset.inter_subset_right,hc⟩ le_rfl)))

theorem intersectNames_capture (j : CompleteLatticeHom A D) (k : CompleteLatticeHom D C)
    (E : X → A) (u : Finset X → A) (hu : ∀ G,u G ≤ finiteBound E G)
    (z : Finset X → D) (y : X → C) (hy : ∀ x,y x ≤ k (j (E x))) (r : C)
    (hc : ∀ F,r ⊓ k (z F) ≤ ⨆ x : ↥F,y x.val) (H : Finset X) :
    r ⊓ k (intersectNames j u z H) ≤ ⨆ x : ↥H,y x.val := by
  classical
  simp only [intersectNames,familyMap,map_iSup,inf_iSup_eq]
  refine iSup_le fun p => iSup_le fun hp => ?_
  change r ⊓ k (z p.1 ⊓ j (u p.2)) ≤ _
  rw [map_inf,← inf_assoc]
  apply (inf_le_inf (hc p.1) le_rfl).trans
  rw [iSup_inf_eq]
  apply iSup_le
  intro x
  by_cases hx : x.val ∈ p.2
  · exact le_iSup_of_le (⟨x.val,hp ▸ Finset.mem_inter.mpr ⟨x.property,hx⟩⟩ : ↥H)
      inf_le_left
  · have hbound := OrderHomClass.mono k (OrderHomClass.mono j ((hu p.2).trans
      (finiteBound_le hx)))
    rw [map_compl',map_compl'] at hbound
    exact ((inf_le_inf (hy x.val) hbound).trans_eq inf_compl_eq_bot).trans bot_le

noncomputable def unionSmall (d : ℕ) (F : Finset (Finset X)) : Finset X := by
  classical
  exact (F.filter fun H => H.card ≤ d).biUnion id

theorem card_unionSmall (d : ℕ) (F : Finset (Finset X)) :
    (unionSmall d F).card ≤ F.card * d := by
  classical
  exact (Finset.card_biUnion_le_card_mul _ _ d
    (fun H hH => (Finset.mem_filter.mp hH).2)).trans
      (Nat.mul_le_mul_right d (Finset.card_filter_le _ _))

theorem mem_unionSmall {d : ℕ} {F : Finset (Finset X)} {H : Finset X}
    (hH : H ∈ F) (hc : H.card ≤ d) {x : X} (hx : x ∈ H) : x ∈ unionSmall d F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨H,Finset.mem_filter.mpr ⟨hH,hc⟩,hx⟩

end Michael
