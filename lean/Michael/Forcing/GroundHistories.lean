module

public import Michael.Forcing.GroundAlphabet
public import Michael.Forcing.GroundEmbeddings
public import Michael.Forcing.GroundNatural

/-!
# Histories with internal countable support

The blank is the empty set of the ground. Membership in the support is a
formula, and its size is measured by a graph in the same structure. The
parameter w can be any bound for the support. Taking the ground's ω gives
the history sets of the countable-support iteration.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}

/-- A nonblank coordinate, including a singleton coding an empty graph. -/
def groundActive (f j : M) : Prop := ∃ x, graphAt f j x ∧ ¬ isEmptySet x

def groundActiveF (f j : Fin n) : Code n :=
  exQ (graphAtF f.castSucc j.castSucc (Fin.last n) ⊓ notQ (isEmptySetF (Fin.last n)))

theorem realize_groundActive (f j : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundActiveF f j).Realize a v ↔ groundActive (v f) (v j) := by
  simp only [groundActiveF, groundActive, exQ, notQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_graphAt,
    realize_isEmptySet, Fin.snoc_last, Fin.snoc_castSucc]

def groundSupport (S f i : M) : Prop :=
  ∀ j, belongs j S ↔ belongs j i ∧ groundActive f j

def groundSupportF (S f i : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) S.castSucc)
    (belongsF (Fin.last n) i.castSucc ⊓ groundActiveF f.castSucc (Fin.last n)))

theorem realize_groundSupport (S f i : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSupportF S f i).Realize a v ↔ groundSupport (v S) (v f) (v i) := by
  simp only [groundSupportF, groundSupport, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs,
    realize_groundActive, Fin.snoc_last, Fin.snoc_castSucc]

def groundSmallSupport (f i w : M) : Prop :=
  ∃ S, groundSupport S f i ∧ embeds S w

def groundSmallSupportF (f i w : Fin n) : Code n :=
  exQ (groundSupportF (Fin.last n) f.castSucc i.castSucc ⊓ embedsF (Fin.last n) w.castSucc)

theorem realize_groundSmallSupport (f i w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSmallSupportF f i w).Realize a v ↔ groundSmallSupport (v f) (v i) (v w) := by
  simp only [groundSmallSupportF, groundSmallSupport, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundSupport, realize_embeds,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- The underlying history type before the comparison tables are chosen. -/
def groundHistory (f i C w : M) : Prop :=
  groundPrefix f i C ∧ groundSmallSupport f i w

def groundHistoryF (f i C w : Fin n) : Code n :=
  groundPrefixF f i C ⊓ groundSmallSupportF f i w

theorem realize_groundHistory (f i C w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundHistoryF f i C w).Realize a v ↔ groundHistory (v f) (v i) (v C) (v w) := by
  simp only [groundHistoryF, groundHistory, BoundedFormula.realize_inf,
    realize_groundPrefix, realize_groundSmallSupport]

def groundHistories (H i C w : M) : Prop := ∀ f, belongs f H ↔ groundHistory f i C w

def groundHistoriesF (H i C w : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) H.castSucc)
    (groundHistoryF (Fin.last n) i.castSucc C.castSucc w.castSucc))

theorem realize_groundHistories (H i C w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundHistoriesF H i C w).Realize a v ↔ groundHistories (v H) (v i) (v C) (v w) := by
  simp only [groundHistoriesF, groundHistories, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_belongs, realize_groundHistory,
    Fin.snoc_last, Fin.snoc_castSucc]

def groundBlank (f i : M) : Prop :=
  functionOn f i ∧ ∀ j x, graphAt f j x → isEmptySet x

def groundBlankF (f i : Fin n) : Code n :=
  functionOnF f i ⊓ allQ (allQ (impQ
    (graphAtF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (isEmptySetF (Fin.last (n+1)))))

theorem realize_groundBlank (f i : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundBlankF f i).Realize a v ↔ groundBlank (v f) (v i) := by
  simp only [groundBlankF, groundBlank, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_functionOn,
    realize_graphAt, realize_isEmptySet, Fin.snoc_last, Fin.snoc_castSucc]

variable {i j κ K C f g w A B S T X H x y : M}

theorem groundSupport.subset (hS : groundSupport S f i) : isSubset S i :=
  fun j hj => ((hS j).mp hj).1

theorem groundBlank.support (hf : groundBlank f i) (hS : isEmptySet S) :
    groundSupport S f i := by
  intro j
  exact iff_of_false (hS j) fun ⟨_,x,hx,hne⟩ => hne (hf.2 j x hx)

theorem groundHistories.subset (hH : groundHistories H i C w) (hX : groundPrefixes X i C) :
    isSubset H X :=
  fun f hf => (hX f).mpr (((hH f).mp hf).1)

variable [M ⊨ ZFC.theory]

theorem ground_support (f i : M) : ∃! S, groundSupport S f i := by
  obtain ⟨S,hS⟩ := ground_separate i (groundActiveF 0 1) ![f]
  have hs : groundSupport S f i := by
    intro j
    simp only [hS,realize_groundActive]
    rfl
  exact ⟨S,hs,fun T ht => extensionality fun j => (ht j).trans (hs j).symm⟩

theorem groundSupport.empty_iff (hS : groundSupport S f i) (hf : functionOn f i) :
    isEmptySet S ↔ groundBlank f i := by
  constructor
  · intro he
    refine ⟨hf,fun j x hx => ?_⟩
    by_contra hne
    exact he j ((hS j).mpr ⟨hf.domain hx,x,hx,hne⟩)
  · rintro hb j hj
    obtain ⟨_,x,hx,hne⟩ := (hS j).mp hj
    exact hne (hb.2 j x hx)

theorem groundPrefixes.histories (hX : groundPrefixes X i C) (w : M) :
    ∃! H, groundHistories H i C w := by
  obtain ⟨H,hH⟩ := ground_separate X (groundSmallSupportF 2 0 1) ![i,w]
  have hh : groundHistories H i C w := by
    intro f
    simp only [hH,hX f,realize_groundSmallSupport]
    rfl
  exact ⟨H,hh,fun D hd => extensionality fun f => (hd f).trans (hh f).symm⟩

omit [M ⊨ ZFC.theory] in
theorem graphAt.mono (hx : graphAt f j x) (hfg : isSubset f g) : graphAt g j x := by
  obtain ⟨p,hp,h⟩ := hx
  exact ⟨p,hfg p hp,h⟩

omit [M ⊨ ZFC.theory] in
theorem functionOn.entry (hf : functionOn f i) (hj : belongs j i) :
    ∃! x, graphAt f j x := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨x,_,hx,hu⟩ := h.2 j hj
  exact ⟨x,hx,hu⟩

theorem functionOn.single (hf : functionOn f i) (hx : graphAt f j x) (hy : graphAt f j y) :
    x = y :=
  (hf.entry (hf.domain hx)).unique hx hy

theorem functionOn.ext (hf : functionOn f i) (hg : functionOn g i)
    (h : ∀ j, belongs j i → ∀ x, graphAt f j x ↔ graphAt g j x) : f = g := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  apply extensionality
  intro p
  constructor
  · intro hp
    obtain ⟨j,hj,x,_,hpair⟩ := hf.1 p hp
    exact (graphAt_iff hpair g).mp ((h j hj x).mp ⟨p,hp,hpair⟩)
  · intro hp
    obtain ⟨j,hj,x,_,hpair⟩ := hg.1 p hp
    exact (graphAt_iff hpair f).mp ((h j hj x).mpr ⟨p,hp,hpair⟩)

/-- Inside the model a restriction is determined by its domain and
inclusion of graphs. The same representation occurs in recursive entries. -/
def groundRestriction (g f i : M) : Prop := functionOn g i ∧ isSubset g f

def groundRestrictionF (g f i : Fin n) : Code n := functionOnF g i ⊓ isSubsetF g f

omit [M ⊨ ZFC.theory] in
theorem realize_groundRestriction (g f i : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRestrictionF g f i).Realize a v ↔ groundRestriction (v g) (v f) (v i) := by
  simp only [groundRestrictionF, groundRestriction, BoundedFormula.realize_inf,
    realize_functionOn, realize_isSubset]

theorem groundRestriction.at_iff (hg : groundRestriction g f i) (hf : functionOn f κ)
    (hj : belongs j i) (x : M) : graphAt g j x ↔ graphAt f j x := by
  refine ⟨fun h => h.mono hg.2,fun h => ?_⟩
  obtain ⟨y,hy,_⟩ := hg.1.entry hj
  exact hf.single (hy.mono hg.2) h ▸ hy

theorem groundRestriction.unique (hg : groundRestriction g f i) (hf : functionOn f κ)
    {u : M} (hu : groundRestriction u f i) : g = u :=
  hg.1.ext hu.1 fun _ hj x => (hg.at_iff hf hj x).trans (hu.at_iff hf hj x).symm

omit [M ⊨ ZFC.theory] in
theorem groundRestriction.trans (hg : groundRestriction g f i) {u : M}
    (hu : groundRestriction f u κ) : groundRestriction g u i :=
  ⟨hg.1,fun p hp => hu.2 p (hg.2 p hp)⟩

theorem functionOn.restrict (hf : functionOn f κ) (hi : isSubset i κ) :
    ∃! g, groundRestriction g f i := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨g,hg,hgf⟩ := ground_graph_restrict f i B (fun j hj => by
    obtain ⟨y,hy,hfy,_⟩ := hB.2 j (hi j hj)
    exact ⟨y,hy,hfy⟩) (fun j hj _ _ => hB.single (hi j hj))
  have hr : groundRestriction g f i := ⟨⟨B,hg⟩,hgf⟩
  exact ⟨g,hr,fun _ hu => hu.unique ⟨B,hB⟩ hr⟩

theorem groundPrefix.restrict_alphabet (hg : groundRestriction g C i)
    (hC : functionOn C κ) : groundPrefix f i g ↔ groundPrefix f i C := by
  refine and_congr_right fun hf => ?_
  constructor
  · intro h j x hj
    obtain ⟨Y,hY,hx⟩ := h j x hj
    exact ⟨Y,hY.mono hg.2,hx⟩
  · intro h j x hj
    obtain ⟨Y,hY,hx⟩ := h j x hj
    exact ⟨Y,(hg.at_iff hC (hf.domain hj) Y).mpr hY,hx⟩

/-- Form the raw prefix product even for a proper subdomain of the
alphabet sequence. The product is a set of the prescribed model. -/
theorem ground_prefixes_on (hC : functionOn C κ) (hi : isSubset i κ) :
    ∃! X, groundPrefixes X i C := by
  obtain ⟨g,hg,_⟩ := hC.restrict hi
  obtain ⟨X,hX,_⟩ := ground_prefixes hg.1
  have hx : groundPrefixes X i C := by
    intro f
    exact (hX f).trans (groundPrefix.restrict_alphabet hg hC)
  exact ⟨X,hx,fun D hd => extensionality fun f => (hd f).trans (hx f).symm⟩

theorem ground_histories (hC : functionOn C κ) (hi : isSubset i κ) (w : M) :
    ∃! H, groundHistories H i C w :=
  (ground_prefixes_on hC hi).exists.elim fun _ hX => hX.histories w

theorem groundAlphabet.histories (hC : groundAlphabet κ K C) (hi : isSubset i κ) (w : M) :
    ∃! H, groundHistories H i C w :=
  ground_histories hC.1 hi w

/-- Separation finds exactly the part of the old support in the new domain. -/
theorem groundRestriction.support (hg : groundRestriction g f i) (hf : functionOn f κ)
    (hS : groundSupport S f κ) (hT : groundSupport T g i) :
    ∀ j, belongs j T ↔ belongs j i ∧ belongs j S := by
  intro j
  refine (hT j).trans (and_congr_right fun hj => ?_)
  constructor
  · rintro ⟨x,hx,hn⟩
    exact (hS j).mpr ⟨hf.domain (hx.mono hg.2),x,hx.mono hg.2,hn⟩
  · intro h
    obtain ⟨_,x,hx,hn⟩ := (hS j).mp h
    exact ⟨x,(hg.at_iff hf hj x).mpr hx,hn⟩

theorem groundRestriction.history (hg : groundRestriction g f i)
    (hf : groundHistory f κ C w) : groundHistory g i C w := by
  obtain ⟨hp,S,hS,hs⟩ := hf
  obtain ⟨T,hT,_⟩ := ground_support g i
  refine ⟨⟨hg.1,fun j x hx => hp.2 j x (hx.mono hg.2)⟩,T,hT,embeds.of_subset ?_ hs⟩
  exact fun j hj => ((hg.support hp.1 hS hT j).mp hj).2

theorem groundHistory.restrict (hf : groundHistory f κ C w) (hi : isSubset i κ) :
    ∃! g, groundRestriction g f i ∧ groundHistory g i C w := by
  obtain ⟨g,hg,hu⟩ := hf.1.1.restrict hi
  exact ⟨g,⟨hg,hg.history hf⟩,fun u h => hu u h.1⟩

theorem groundBlank.at_iff (hf : groundBlank f i) (hj : belongs j i) (x : M) :
    graphAt f j x ↔ isEmptySet x := by
  refine ⟨hf.2 j x,fun he => ?_⟩
  obtain ⟨y,hy,_⟩ := hf.1.entry hj
  exact (hf.2 j y hy).unique he ▸ hy

theorem ground_blank (i : M) : ∃! f, groundBlank f i := by
  obtain ⟨_,⟨e,_,he⟩,_⟩ := ground_inductive M
  obtain ⟨B,f,hf,hg⟩ := ground_function i (isEmptySetF 1) (default : Fin 0 → M)
    (fun _ _ => by
      simp only [realize_isEmptySet]
      change ∃! x : M, isEmptySet x
      exact ⟨e,he,fun _ hx => hx.unique he⟩)
  simp only [realize_isEmptySet] at hg
  have hfi : functionOn f i := ⟨B,hf.1⟩
  have hb : groundBlank f i := ⟨hfi,fun j x hx => (hg j (hfi.domain hx) x).mp hx⟩
  exact ⟨f,hb,fun _ h => h.1.ext hfi fun _ hj x =>
    (h.at_iff hj x).trans (hb.at_iff hj x).symm⟩

theorem groundBlank.history (hf : groundBlank f i) (hC : groundAlphabet κ K C)
    (hi : isSubset i κ) (w : M) : groundHistory f i C w := by
  obtain ⟨S,hS,_⟩ := ground_support f i
  have hs := (hS.empty_iff hf.1).mpr hf
  refine ⟨⟨hf.1,?_⟩,S,hS,embeds.subset fun j hj => (hs j hj).elim⟩
  intro j x hx
  obtain ⟨Y,hY,_⟩ := hC.1.entry (hi j (hf.1.domain hx))
  exact ⟨Y,hY,hC.blank (hf.2 j x hx) hY⟩

theorem groundAlphabet.blankHistory (hC : groundAlphabet κ K C) (hi : isSubset i κ) (w : M) :
    ∃! f, groundHistory f i C w ∧ groundBlank f i := by
  obtain ⟨f,hf,hu⟩ := ground_blank i
  exact ⟨f,⟨hf.history hC hi w,hf⟩,fun g hg => hu g hg.2⟩

/-- The graph giving all history sets for domains in D. Taking D to be
the successor of κ includes the full domain in the same graph. -/
def groundHistoryLevels (L D C w : M) : Prop :=
  functionOn L D ∧ ∀ i H, graphAt L i H → groundHistories H i C w

def groundHistoryLevelsF (L D C w : Fin n) : Code n :=
  functionOnF L D ⊓ allQ (allQ (impQ
    (graphAtF L.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundHistoriesF (Fin.last (n+1)) (Fin.last n).castSucc C.castSucc.castSucc
      w.castSucc.castSucc)))

omit [M ⊨ ZFC.theory] in
theorem realize_groundHistoryLevels (L D C w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundHistoryLevelsF L D C w).Realize a v ↔
      groundHistoryLevels (v L) (v D) (v C) (v w) := by
  simp only [groundHistoryLevelsF, groundHistoryLevels, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_functionOn,
    realize_graphAt, realize_groundHistories, Fin.snoc_last, Fin.snoc_castSucc]

variable {L D : M}

theorem groundHistoryLevels.at_iff (hL : groundHistoryLevels L D C w)
    (hi : belongs i D) (H : M) : graphAt L i H ↔ groundHistories H i C w := by
  refine ⟨hL.2 i H,fun h => ?_⟩
  obtain ⟨X,hX,_⟩ := hL.1.entry hi
  have he : X = H := extensionality fun f => (hL.2 i X hX f).trans (h f).symm
  exact he ▸ hX

theorem ground_history_levels (hC : functionOn C κ) (hD : ∀ i, belongs i D → isSubset i κ)
    (w : M) : ∃! L, groundHistoryLevels L D C w := by
  let φ : Code 4 := groundHistoriesF 3 2 0 1
  have hφ (i H : M) : φ.Realize default (Fin.snoc (Fin.snoc ![C,w] i) H) ↔
      groundHistories H i C w := realize_groundHistories _ _ _ _ _ _
  obtain ⟨B,L,hL,h⟩ := ground_function D φ ![C,w] (fun i hi => by
    simp only [hφ]
    exact ground_histories hC (hD i hi) w)
  have hl : functionOn L D := ⟨B,hL.1⟩
  have hh : groundHistoryLevels L D C w :=
    ⟨hl,fun i H he => (hφ i H).mp ((h i (hl.domain he) H).mp he)⟩
  exact ⟨L,hh,fun _ hu => hu.1.ext hl fun _ hi H =>
    (hu.at_iff hi H).trans (hh.at_iff hi H).symm⟩

theorem groundAlphabet.levels (hC : groundAlphabet κ K C) (hκ : ordinalSet κ) (w : M) :
    ∃ D, isSuccessor κ D ∧ ∃! L, groundHistoryLevels L D C w := by
  obtain ⟨D,hd⟩ := ground_successor κ
  refine ⟨D,hd,ground_history_levels hC.1 ?_ w⟩
  intro i hi
  rcases (hd i).mp hi with hi | rfl
  · exact hκ.1 i hi
  · exact fun _ hx => hx

/-- The set of full histories and its all-blank member exist jointly
with every proper history level, for the ω of the prescribed model. -/
theorem ground_history_system (κ K : M) (hκ : ordinalSet κ) :
    ∃ w C D L H t, omegaSet w ∧ groundAlphabet κ K C ∧ isSuccessor κ D ∧
      groundHistoryLevels L D C w ∧ graphAt L κ H ∧ groundHistories H κ C w ∧
      belongs t H ∧ groundBlank t κ := by
  obtain ⟨w,hw⟩ := ground_omega M
  obtain ⟨C,hC,_⟩ := ground_alphabet κ K hκ
  obtain ⟨D,hD,L,hL,_⟩ := hC.levels hκ w
  obtain ⟨H,hH,_⟩ := hL.1.entry ((hD κ).mpr (.inr rfl))
  obtain ⟨t,⟨ht,hb⟩,_⟩ := hC.blankHistory (show isSubset κ κ from fun _ hx => hx) w
  have hh := hL.2 κ H hH
  exact ⟨w,C,D,L,H,t,hw,hC,hD,hL,hH,hh,(hh t).mpr ht,hb⟩

end Michael.Internal
