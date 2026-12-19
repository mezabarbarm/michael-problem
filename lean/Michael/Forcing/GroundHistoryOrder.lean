module

public import Michael.Forcing.GroundSplice

/-!
# Comparison tables and the internal history order

A sequence T assigns a table t to each coordinate. An entry of t has
the form (a,(x,y)), where a is the earlier part of the stronger history.
Only entries at histories of internally countable support are consulted.
The local laws require persistence under strengthening of a. No global
preorder or projection law is assumed.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundComparison (T j a x y : M) : Prop :=
  ∃ t, graphAt T j t ∧ atomLookup t a x y

def groundComparisonF (T j a x y : Fin n) : Code n :=
  exQ (graphAtF T.castSucc j.castSucc (Fin.last n) ⊓
    atomLookupF (Fin.last n) a.castSucc x.castSucc y.castSucc)

theorem realize_groundComparison (T j a x y : Fin n) (d : Empty → M) (v : Fin n → M) :
    (groundComparisonF T j a x y).Realize d v ↔
      groundComparison (v T) (v j) (v a) (v x) (v y) := by
  simp only [groundComparisonF, groundComparison, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_graphAt, realize_atomLookup,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- The coordinate test uses only the restriction of p, never that of q. -/
def groundHistoryLE (T i p q : M) : Prop :=
  ∀ j, belongs j i → ∀ a x y, groundRestriction a p j → graphAt p j x → graphAt q j y →
    groundComparison T j a x y

def groundHistoryLEF (T i p q : Fin n) : Code n :=
  let j := (Fin.last n).castSucc.castSucc.castSucc
  let a := (Fin.last (n+1)).castSucc.castSucc
  let x := (Fin.last (n+2)).castSucc
  let y := Fin.last (n+3)
  let lift := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) i.castSucc) (allQ (allQ (allQ
    (impQ (groundRestrictionF a (lift p) j)
      (impQ (graphAtF (lift p) j x) (impQ (graphAtF (lift q) j y)
        (groundComparisonF (lift T) j a x y))))))))

theorem realize_groundHistoryLE (T i p q : Fin n) (d : Empty → M) (v : Fin n → M) :
    (groundHistoryLEF T i p q).Realize d v ↔ groundHistoryLE (v T) (v i) (v p) (v q) := by
  simp only [groundHistoryLEF, groundHistoryLE, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_belongs, realize_groundRestriction,
    realize_graphAt, realize_groundComparison, Fin.snoc_last, Fin.snoc_castSucc]

/-- One table is a preorder with blank top at each admissible prefix,
and each comparison persists when this prefix is strengthened. -/
def groundTableLaws (t T i C w : M) : Prop :=
  ∀ a, groundHistory a i C w → ∀ Y, graphAt C i Y → ∀ x, belongs x Y →
    atomLookup t a x x ∧
    (∀ e, isEmptySet e → atomLookup t a x e) ∧
    (∀ y z, belongs y Y → belongs z Y → atomLookup t a x y → atomLookup t a y z →
      atomLookup t a x z) ∧
    (∀ b y, groundHistory b i C w → belongs y Y → groundHistoryLE T i a b →
      atomLookup t b x y → atomLookup t a x y)

def groundTableLawsF (t T i C w : Fin n) : Code n :=
  let a := (Fin.last n).castSucc.castSucc
  let Y := (Fin.last (n+1)).castSucc
  let x := Fin.last (n+2)
  let t' := t.castSucc.castSucc.castSucc
  let l := fun k : Fin (n+3) => k.castSucc.castSucc
  let u := (Fin.last (n+3)).castSucc
  let v := Fin.last (n+4)
  let h := fun k : Fin n => l k.castSucc.castSucc.castSucc
  let topLaw := allQ (impQ (isEmptySetF (Fin.last (n+3)))
    (atomLookupF t'.castSucc a.castSucc x.castSucc (Fin.last (n+3))))
  let transLaw := allQ (allQ (impQ (belongsF u (l Y)) (impQ (belongsF v (l Y))
    (impQ (atomLookupF (l t') (l a) (l x) u) (impQ (atomLookupF (l t') (l a) u v)
      (atomLookupF (l t') (l a) (l x) v))))))
  let monoLaw := allQ (allQ (impQ (groundHistoryF u (h i) (h C) (h w))
    (impQ (belongsF v (l Y)) (impQ (groundHistoryLEF (h T) (h i) (l a) u)
      (impQ (atomLookupF (l t') u (l x) v) (atomLookupF (l t') (l a) (l x) v))))))
  allQ (impQ (groundHistoryF (Fin.last n) i.castSucc C.castSucc w.castSucc)
    (allQ (impQ (graphAtF C.castSucc.castSucc i.castSucc.castSucc (Fin.last (n+1)))
      (allQ (impQ (belongsF x Y) (atomLookupF t' a x x ⊓
        (topLaw ⊓ (transLaw ⊓ monoLaw))))))))

theorem realize_groundTableLaws (t T i C w : Fin n) (d : Empty → M) (v : Fin n → M) :
    (groundTableLawsF t T i C w).Realize d v ↔
      groundTableLaws (v t) (v T) (v i) (v C) (v w) := by
  simp only [groundTableLawsF, groundTableLaws, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_groundHistory,
    realize_graphAt, realize_belongs, realize_atomLookup, realize_isEmptySet,
    realize_groundHistoryLE, Fin.snoc_last, Fin.snoc_castSucc]

def groundRules (T κ C w : M) : Prop :=
  functionOn T κ ∧ ∀ i t, graphAt T i t → groundTableLaws t T i C w

def groundRulesF (T κ C w : Fin n) : Code n :=
  functionOnF T κ ⊓ allQ (allQ (impQ
    (graphAtF T.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundTableLawsF (Fin.last (n+1)) T.castSucc.castSucc (Fin.last n).castSucc
      C.castSucc.castSucc w.castSucc.castSucc)))

theorem realize_groundRules (T κ C w : Fin n) (d : Empty → M) (v : Fin n → M) :
    (groundRulesF T κ C w).Realize d v ↔ groundRules (v T) (v κ) (v C) (v w) := by
  simp only [groundRulesF, groundRules, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_functionOn,
    realize_graphAt, realize_groundTableLaws, Fin.snoc_last, Fin.snoc_castSucc]

/-- Exact representation by a set of Kuratowski pairs, with no extraneous members. -/
def groundHistoryOrder (R H T i : M) : Prop :=
  ∀ z, belongs z R ↔ ∃ p, belongs p H ∧ ∃ q, belongs q H ∧
    groundHistoryLE T i p q ∧ pairCode z p q

def groundHistoryOrderF (R H T i : Fin n) : Code n :=
  let p := (Fin.last (n+1)).castSucc
  let q := Fin.last (n+2)
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  allQ (iffQ (belongsF (Fin.last n) R.castSucc)
    (exQ (belongsF (Fin.last (n+1)) H.castSucc.castSucc ⊓
      exQ (belongsF q (l H) ⊓ (groundHistoryLEF (l T) (l i) p q ⊓
        pairCodeF (Fin.last n).castSucc.castSucc p q)))))

theorem realize_groundHistoryOrder (R H T i : Fin n) (d : Empty → M) (v : Fin n → M) :
    (groundHistoryOrderF R H T i).Realize d v ↔
      groundHistoryOrder (v R) (v H) (v T) (v i) := by
  simp only [groundHistoryOrderF, groundHistoryOrder, allQ, iffQ, exQ,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_belongs, realize_groundHistoryLE, realize_pairCode,
    Fin.snoc_last, Fin.snoc_castSucc]

variable {T U κ K C w H R i j A p q r a b t x y z Y : M}

theorem groundHistoryLE.restrict (h : groundHistoryLE T i p q)
    (hA : isSubset A i) (ha : groundRestriction a p A) (hb : groundRestriction b q A) :
    groundHistoryLE T A a b :=
  fun j hj u x y hu hx hy => h j (hA j hj) u x y (hu.trans ha) (hx.mono ha.2) (hy.mono hb.2)

variable [M ⊨ ZFC.theory]

theorem ground_history_order (H T i : M) : ∃! R, groundHistoryOrder R H T i := by
  obtain ⟨R,hR⟩ := ground_graph H H (groundHistoryLEF 0 1 2 3) ![T,i]
  simp only [realize_groundHistoryLE] at hR
  have hr : groundHistoryOrder R H T i := hR
  exact ⟨R,hr,fun _ h => extensionality fun z => (h z).trans (hr z).symm⟩

theorem groundHistoryOrder.at_iff (hR : groundHistoryOrder R H T i) (p q : M) :
    graphAt R p q ↔ belongs p H ∧ belongs q H ∧ groundHistoryLE T i p q := by
  obtain ⟨z,hz⟩ := pairCode_exists p q
  refine (graphAt_iff hz R).trans ((hR z).trans ?_)
  constructor
  · rintro ⟨u,hu,v,hv,h,hpair⟩
    obtain ⟨rfl,rfl⟩ := hz.inj hpair
    exact ⟨hu,hv,h⟩
  · exact fun ⟨hp,hq,h⟩ => ⟨p,hp,q,hq,h,hz⟩

theorem groundComparison.at_iff (hT : functionOn T κ) (ht : graphAt T j t) :
    groundComparison T j a x y ↔ atomLookup t a x y := by
  refine ⟨?_,fun h => ⟨t,ht,h⟩⟩
  rintro ⟨s,hs,h⟩
  exact hT.single hs ht ▸ h

theorem groundPrefix.letter (hp : groundPrefix p i C) (hC : functionOn C κ)
    (hY : graphAt C j Y) (hx : graphAt p j x) : belongs x Y := by
  obtain ⟨Z,hZ,hx⟩ := hp.2 _ _ hx
  exact hC.single hZ hY ▸ hx

theorem groundRules.refl (hT : groundRules T κ C w) (hi : isSubset i κ)
    (hp : groundHistory p i C w) : groundHistoryLE T i p p := by
  intro j hj a x y ha hx hy
  obtain rfl := hp.1.1.single hx hy
  obtain ⟨Y,hY,hxY⟩ := hp.1.2 j x hx
  obtain ⟨t,ht,_⟩ := hT.1.entry (hi j hj)
  exact ⟨t,ht,(hT.2 j t ht a (ha.history hp) Y hY x hxY).1⟩

theorem groundRules.top (hT : groundRules T κ C w) (hi : isSubset i κ)
    (hp : groundHistory p i C w) (hb : groundBlank b i) : groundHistoryLE T i p b := by
  intro j hj a x y ha hx hy
  obtain ⟨Y,hY,hxY⟩ := hp.1.2 j x hx
  obtain ⟨t,ht,_⟩ := hT.1.entry (hi j hj)
  exact ⟨t,ht,(hT.2 j t ht a (ha.history hp) Y hY x hxY).2.1 y (hb.2 j y hy)⟩

theorem groundRules.trans {D : M} (hT : groundRules T κ C w) (hC : functionOn C D)
    (hi : isSubset i κ) (hi' : transitiveSet i) (hp : groundHistory p i C w)
    (hq : groundHistory q i C w) (hr : groundHistory r i C w)
    (hpq : groundHistoryLE T i p q) (hqr : groundHistoryLE T i q r) :
    groundHistoryLE T i p r := by
  intro j hj a x z ha hx hz
  obtain ⟨Y,hY,hxY⟩ := hp.1.2 j x hx
  obtain ⟨t,ht,_⟩ := hT.1.entry (hi j hj)
  obtain ⟨b,hb,_⟩ := hq.1.1.restrict (hi' j hj)
  obtain ⟨y,hy,_⟩ := hq.1.1.entry hj
  have hyY := hq.1.letter hC hY hy
  have hzY := hr.1.letter hC hY hz
  have hxy := (groundComparison.at_iff hT.1 ht).mp (hpq j hj a x y ha hx hy)
  have hyz := (groundComparison.at_iff hT.1 ht).mp (hqr j hj b y z hb hy hz)
  have hle := hpq.restrict (hi' j hj) ha hb
  have hmono := (hT.2 j t ht a (ha.history hp) Y hY y hyY).2.2.2
  have hyz' := hmono b z (hb.history hq) hzY hle hyz
  exact ⟨t,ht,(hT.2 j t ht a (ha.history hp) Y hY x hxY).2.2.1 y z hyY hzY hxy hyz'⟩

theorem groundRules.isOrder {D : M} (hT : groundRules T κ C w) (hC : groundAlphabet D K C)
    (hi : isSubset i κ) (hd : isSubset i D) (hi' : transitiveSet i) (hH : groundHistories H i C w)
    (hR : groundHistoryOrder R H T i) (hb : groundBlank b i) : forcingOrder H R b := by
  have ht := (hH b).mpr (hb.history hC hd w)
  refine ⟨?_,?_,?_,ht,?_⟩
  · intro p hp
    exact (hR.at_iff p p).mpr ⟨hp,hp,hT.refl hi ((hH p).mp hp)⟩
  · intro p q h
    obtain ⟨hp,hq,_⟩ := (hR.at_iff p q).mp h
    exact ⟨hp,hq⟩
  · intro p q r h k
    obtain ⟨hp,hq,hpq⟩ := (hR.at_iff p q).mp h
    obtain ⟨_,hr,hqr⟩ := (hR.at_iff q r).mp k
    exact (hR.at_iff p r).mpr ⟨hp,hr,hT.trans hC.1 hi hi' ((hH p).mp hp)
      ((hH q).mp hq) ((hH r).mp hr) hpq hqr⟩
  · intro p hp
    exact (hR.at_iff p b).mpr ⟨hp,ht,hT.top hi ((hH p).mp hp) hb⟩

/-- The carrier, relation and greatest element at a stage are all sets of M. -/
theorem groundRules.order (hT : groundRules T κ C w) (hC : groundAlphabet κ K C)
    (hi : isSubset i κ) (hi' : transitiveSet i) :
    ∃ H R b, groundHistories H i C w ∧ groundHistoryOrder R H T i ∧
      groundBlank b i ∧ forcingOrder H R b := by
  obtain ⟨H,hH,_⟩ := hC.histories hi w
  obtain ⟨R,hR,_⟩ := ground_history_order H T i
  obtain ⟨b,hb,_⟩ := ground_blank i
  exact ⟨H,R,b,hH,hR,hb,hT.isOrder hC hi hi hi' hH hR hb⟩

/-- For a partial sequence T, the ambient alphabet can extend past its
domain. This is the version needed at a recursive step. -/
theorem groundRules.prefixOrder {D : M} (hT : groundRules T i C w)
    (hC : groundAlphabet D K C) (hi : isSubset i D) (hi' : transitiveSet i)
    (hH : groundHistories H i C w) (hR : groundHistoryOrder R H T i)
    (hb : groundBlank b i) : forcingOrder H R b :=
  hT.isOrder hC (fun _ h => h) hi hi' hH hR hb

end Michael.Internal
