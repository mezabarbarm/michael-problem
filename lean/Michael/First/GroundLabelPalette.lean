module

public import Michael.First.GroundLabelAnchors

/-!
# Selecting finitely many colors at each coordinate

Slot zero is reserved for the initial block. Each remaining slot
handles one pair consisting of a block and a requested lower bound.
The new color agrees with its parent whenever the slot would lie
outside the budget.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundPaletteRow (Y g i V : M) : Prop :=
  ∃ a, graphAt g i a ∧ embeds V a ∧ ∀ j, belongs j a → ∀ u, groundSequenceDigit Y j i u → belongs
    u V

def groundPaletteRowF (Y g i V : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  exQ (graphAtF g.castSucc i.castSucc (Fin.last n) ⊓ (embedsF V.castSucc (Fin.last n) ⊓ allQ (impQ
    (belongsF (Fin.last (n+1)) (Fin.last n).castSucc) (allQ (impQ (groundSequenceDigitF (l3 Y)
    (Fin.last (n+1)).castSucc (l3 i) (Fin.last (n+2))) (belongsF (Fin.last (n+2)) (l3 V)))))))

theorem realize_groundPaletteRow (Y g i V : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundPaletteRowF Y g i V).Realize env vec ↔ groundPaletteRow (vec Y) (vec g) (vec i) (vec V)
      := by
  simp only [groundPaletteRowF, groundPaletteRow, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_graphAt, realize_embeds, realize_belongs, realize_groundSequenceDigit, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundPaletteMatches (g i y v : M) : Prop :=
  ∀ m a, graphAt g m a → ¬ belongs i a → ∀ u, graphAt v m u → graphAt y m u

def groundPaletteMatchesF (g i y v : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (allQ (impQ (graphAtF g.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))) (impQ
    (notQ (belongsF i.castSucc.castSucc (Fin.last (n+1)))) (allQ (impQ (graphAtF (l3 v) (Fin.last
    n).castSucc.castSucc (Fin.last (n+2))) (graphAtF (l3 y) (Fin.last n).castSucc.castSucc
    (Fin.last (n+2))))))))

theorem realize_groundPaletteMatches (g i y v : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundPaletteMatchesF g i y v).Realize env vec ↔ groundPaletteMatches (vec g) (vec i) (vec y)
      (vec v) := by
  simp only [groundPaletteMatchesF, groundPaletteMatches, allQ, impQ, notQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    realize_graphAt, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

def groundPalettePick (w X A U L b g i v : M) : Prop :=
  (isEmptySet i ∧ ∃ k, atomLookup A b k v) ∨ ∃ j s d k y t l, isSuccessor j i ∧ atomLookup L j s d
    ∧ atomLookup A s k y ∧ belongs t U ∧ atomLookup A t l v ∧ groundLabelJump w X s t k d ∧
    groundPaletteMatches g i y v

def groundPalettePickF (w X A U L b g i v : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  let l6 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l7 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  (isEmptySetF i ⊓ exQ (atomLookupF A.castSucc b.castSucc (Fin.last n) v.castSucc)) ⊔ exQ (exQ
    (exQ (exQ (exQ (exQ (exQ (isSuccessorF (l6 (Fin.last n)) (l7 i) ⊓ (atomLookupF (l7 L) (l6
    (Fin.last n)) (l5 (Fin.last (n+1))) (l4 (Fin.last (n+2))) ⊓ (atomLookupF (l7 A) (l5 (Fin.last
    (n+1))) (l3 (Fin.last (n+3))) (Fin.last (n+4)).castSucc.castSucc ⊓ (belongsF (Fin.last
    (n+5)).castSucc (l7 U) ⊓ (atomLookupF (l7 A) (Fin.last (n+5)).castSucc (Fin.last (n+6)) (l7 v)
    ⊓ (groundLabelJumpF (l7 w) (l7 X) (l5 (Fin.last (n+1))) (Fin.last (n+5)).castSucc (l3
    (Fin.last (n+3))) (l4 (Fin.last (n+2))) ⊓ groundPaletteMatchesF (l7 g) (l7 i) (Fin.last
    (n+4)).castSucc.castSucc (l7 v)))))))))))))

theorem realize_groundPalettePick (w X A U L b g i v : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundPalettePickF w X A U L b g i v).Realize env vec ↔ groundPalettePick (vec w) (vec X)
      (vec A) (vec U) (vec L) (vec b) (vec g) (vec i) (vec v) := by
  simp only [groundPalettePickF, groundPalettePick, exQ, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_isEmptySet, realize_atomLookup,
    realize_isSuccessor, realize_belongs, realize_groundLabelJump, realize_groundPaletteMatches,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundPaletteIn (A I b : M) : Prop :=
  ∃ k y, atomLookup A b k y ∧ groundSlalomCovers I y

def groundPaletteInF (A I b : Fin n) : Code n :=
  exQ (exQ (atomLookupF A.castSucc.castSucc b.castSucc.castSucc (Fin.last n).castSucc (Fin.last
    (n+1)) ⊓ groundSlalomCoversF I.castSucc.castSucc (Fin.last (n+1))))

theorem realize_groundPaletteIn (A I b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundPaletteInF A I b).Realize env vec ↔ groundPaletteIn (vec A) (vec I) (vec b) := by
  simp only [groundPaletteInF, groundPaletteIn, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_atomLookup, realize_groundSlalomCovers, Fin.snoc_last,
    Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X R p T B C U A b k y m j z x Y g s i I v L V : M}

theorem ground_palette (hw : omegaSet w) (hg : groundWidth w g) (hY : functionOn Y w)
    (ht : ∀ j y, graphAt Y j y → functionGraph y w B) :
    ∃ I, groundSlalom w g I ∧ ∀ i V, graphAt I i V → groundPaletteRow Y g i V := by
  obtain ⟨I,hI,he⟩ := ground_uniformize w (groundPaletteRowF 0 1 2 3) ![Y,g] (by
    intro i hi
    obtain ⟨a,ha,ha',_⟩ := hg.1.2 i hi
    obtain ⟨V,F,hF,hv⟩ := ground_function a (groundSequenceDigitF 0 2 1 3) ![Y,i] (by
      intro j hj
      obtain ⟨y,hy,_⟩ := hY.entry (hw.transitive _ ha _ hj)
      obtain ⟨u,_,hu,_⟩ := (ht j y hy).2 i hi
      simp only [realize_groundSequenceDigit]
      exact ⟨u,⟨y,hy,hu⟩,fun v hv => groundSequenceDigit.unique hY ht hv ⟨y,hy,hu⟩⟩)
    simp only [realize_groundSequenceDigit] at hv
    simp only [realize_groundPaletteRow]
    exact ⟨V,a,ha',hF.reverse,fun _ hj _ hu => hF.1.value hj ((hv _ hj _).mpr hu)⟩)
  simp only [realize_groundPaletteRow] at he
  change ∀ i V, graphAt I i V → groundPaletteRow Y g i V at he
  refine ⟨I,⟨hI,?_⟩,he⟩
  intro i V hV a ha
  obtain ⟨a',ha',hemb,_⟩ := he _ _ hV
  obtain rfl := hg.1.single (hI.domain hV) ha ha'
  exact hemb

theorem ground_palette_first (hw : omegaSet w) (hg : groundWidth w g)
    (hi : belongs i w) (he : isEmptySet i) (hv : graphAt Y i v)
    (hI : groundSlalom w g I) (hp : ∀ j V, graphAt I j V → groundPaletteRow Y g j V) :
    groundSlalomCovers I v := by
  intro m u V hu hV
  obtain ⟨a,ha,_,hmem⟩ := hp _ _ hV
  have haw := hg.1.value (hI.1.domain hV) ha
  apply hmem i _ u ⟨v,hv,hu⟩
  rcases ground_ordinal_compare (hw.member_ordinal hi) (hw.member_ordinal haw)
      with hlt | rfl | hgt
  · exact hlt
  · exact (hg.2.1 _ _ ha he).elim
  · exact (he _ hgt).elim

omit [M ⊨ ZFC.theory] in
theorem groundPaletteMatches.cover (hm : groundPaletteMatches g i y v)
    (hv : graphAt Y i v) (hp : ∀ j V, graphAt I j V → groundPaletteRow Y g j V)
    (hy : groundSlalomCovers I y) : groundSlalomCovers I v := by
  intro m u V hu hV
  obtain ⟨a,ha,_,hmem⟩ := hp _ _ hV
  by_cases hi : belongs i a
  · exact hmem i hi u ⟨v,hv,hu⟩
  · exact hy m u V (hm m a ha hi u hu) hV

theorem groundLabelAnchors.schedule (H : groundLabelAnchors w X R p T B C U A)
    (hb : belongs b U) :
    ∃ L, functionOn L w ∧
      (∀ j, belongs j w → ∃ s d, belongs s U ∧ belongs d w ∧ atomLookup L j s d) ∧
      ∀ s d, belongs s U → belongs d w → ∃ j, belongs j w ∧ atomLookup L j s d := by
  have hw := H.omega
  have hu := embeds.of_subset (show isSubset U T from fun _ h => ((H.wide _).mp h).1)
    (H.blocks.countable hw)
  obtain ⟨K,hK,_⟩ := ground_product U w
  obtain ⟨W,hW,_⟩ := ground_product w w
  have hk := (hK.embeds hW hu (embeds.refl w)).trans
    (embeds_pairs_omega hw (fun p hp => (hW p).mp hp))
  obtain ⟨e,he,_⟩ := hw.1.1
  obtain ⟨a,ha⟩ := pairCode_exists b e
  obtain ⟨L,hL⟩ := hk.surjection ((hK _).mpr ⟨b,hb,e,he,ha⟩)
  refine ⟨L,⟨K,hL.1⟩,?_,?_⟩
  · intro j hj
    obtain ⟨a,ha,hja,_⟩ := hL.1.2 j hj
    obtain ⟨s,hs,d,hd,ha'⟩ := (hK _).mp ha
    exact ⟨s,d,hs,hd,a,ha',hja⟩
  · intro s d hs hd
    obtain ⟨a,ha⟩ := pairCode_exists s d
    obtain ⟨j,hj,hja⟩ := hL.2 a ((hK _).mpr ⟨s,hs,d,hd,ha⟩)
    exact ⟨j,hj,a,ha,hja⟩

theorem groundLabelAnchors.palette (H : groundLabelAnchors w X R p T B C U A)
    (hb : belongs b U) (hg : groundWidth w g)
    (hl : ∀ j, belongs j w → ∃ s d, belongs s U ∧ belongs d w ∧ atomLookup L j s d) :
    ∃ Y, functionOn Y w ∧ (∀ j y, graphAt Y j y → functionGraph y w B) ∧
      ∀ i v, graphAt Y i v → groundPalettePick w X A U L b g i v := by
  have hw := H.omega
  obtain ⟨Y,hY,he⟩ := ground_uniformize w
    (groundPalettePickF 0 1 2 3 4 5 6 7 8) ![w,X,A,U,L,b,g] (by
      intro i hi
      simp only [realize_groundPalettePick]
      rcases hw.zero_or_successor hi with he | ⟨j,hj,hji⟩
      · obtain ⟨k,y,hy⟩ := H.read b hb
        exact ⟨y,.inl ⟨he,k,hy⟩⟩
      obtain ⟨s,d,hs,hd,hpair⟩ := hl j hj
      obtain ⟨k,y,hy⟩ := H.read s hs
      obtain ⟨m,hm,hbound⟩ := hg.cut hw hi hi
      obtain ⟨t,l,v,ht,hv,hjump,hsame⟩ := H.advance hy hm hd
      exact ⟨v,.inr ⟨j,s,d,k,y,t,l,hji,hpair,hy,ht,hv,hjump,
        fun _ _ ha hn _ hu => (hsame _ (hbound _ _ ha (.inl hn)) _).mpr hu⟩⟩)
  simp only [realize_groundPalettePick] at he
  change ∀ i v, graphAt Y i v → groundPalettePick w X A U L b g i v at he
  refine ⟨Y,hY,?_,he⟩
  intro i v hv
  rcases he _ _ hv with ⟨_,k,hk⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,hk,_⟩
  · exact (H.anchor _ _ _ hk).2.2.1
  · exact (H.anchor _ _ _ hk).2.2.1

theorem groundLabelAnchors.select (H : groundLabelAnchors w X R p T B C U A)
    (hb : belongs b U) (hg : groundWidth w g) :
    ∃ I, groundSlalom w g I ∧ groundPaletteIn A I b ∧
      ∀ s k y, belongs s U → atomLookup A s k y → groundSlalomCovers I y →
        ∀ d, belongs d w → ∃ t, belongs t U ∧ groundPaletteIn A I t ∧ groundLabelJump w X s t k d := by
  have hw := H.omega
  obtain ⟨L,hL,hlist,hsur⟩ := H.schedule hb
  obtain ⟨Y,hY,hy,he⟩ := H.palette hb hg hlist
  obtain ⟨I,hI,hp⟩ := ground_palette hw hg hY hy
  refine ⟨I,hI,?_,?_⟩
  · obtain ⟨e,hew,he0⟩ := hw.1.1
    obtain ⟨v,hv,_⟩ := hY.entry hew
    rcases he _ _ hv with ⟨_,k,hk⟩ | ⟨j,_,_,_,_,_,_,hj,_⟩
    · exact ⟨k,v,hk,ground_palette_first hw hg hew he0 hv hI hp⟩
    · exact (he0 _ ((hj j).mpr (.inr rfl))).elim
  · intro s k y hs hsy hcov d hd
    obtain ⟨j,hj,hpair⟩ := hsur _ _ hs hd
    obtain ⟨i,hi,hji⟩ := hw.1.2 j hj
    obtain ⟨v,hv,_⟩ := hY.entry hi
    rcases he _ _ hv with ⟨hi',_⟩ | ⟨j',_,_,_,_,t,l,hji',hpair',hsy',ht,htv,hjump,hm⟩
    · exact (hi' _ ((hji j).mpr (.inr rfl))).elim
    have hj'w := hw.transitive i hi j' ((hji' j').mpr (.inr rfl))
    obtain rfl := hji.injective (hw.member_ordinal hj) (hw.member_ordinal hj'w) hji'
    obtain ⟨rfl,rfl⟩ := hL.atom_single hpair hpair'
    obtain ⟨rfl,rfl⟩ := H.graph.atom_single hsy hsy'
    exact ⟨t,ht,⟨l,v,htv,hm.cover hv hp hcov⟩,hjump⟩

end Michael.Internal
