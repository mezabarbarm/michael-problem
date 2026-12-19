module

public import Michael.Forcing.GroundHistories
public import Michael.Forcing.GroundCountable

/-!
# Pasting ground histories

On a specified domain, take the coordinate from the second graph on a
marked set and from the first graph elsewhere. Only the selected graph
needs to have a value at the coordinate. This treats both replacement of
an initial segment and concatenation of histories on disjoint domains.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}

def groundSpliceAt (p q A j x : M) : Prop :=
  (belongs j A ∧ graphAt q j x) ∨ (¬ belongs j A ∧ graphAt p j x)

def groundSpliceAtF (p q A j x : Fin n) : Code n :=
  (belongsF j A ⊓ graphAtF q j x) ⊔ (notQ (belongsF j A) ⊓ graphAtF p j x)

theorem realize_groundSpliceAt (p q A j x : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSpliceAtF p q A j x).Realize a v ↔
      groundSpliceAt (v p) (v q) (v A) (v j) (v x) := by
  simp only [groundSpliceAtF, groundSpliceAt, notQ, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_belongs, realize_graphAt]

def groundSplice (r p q i A : M) : Prop :=
  functionOn r i ∧ ∀ j, belongs j i → ∀ x, graphAt r j x ↔ groundSpliceAt p q A j x

def groundSpliceF (r p q i A : Fin n) : Code n :=
  functionOnF r i ⊓ allQ (impQ (belongsF (Fin.last n) i.castSucc)
    (allQ (iffQ (graphAtF r.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
      (groundSpliceAtF p.castSucc.castSucc q.castSucc.castSucc A.castSucc.castSucc
        (Fin.last n).castSucc (Fin.last (n+1))))))

theorem realize_groundSplice (r p q i A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundSpliceF r p q i A).Realize a v ↔
      groundSplice (v r) (v p) (v q) (v i) (v A) := by
  simp only [groundSpliceF, groundSplice, allQ, impQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_functionOn, realize_belongs, realize_graphAt, realize_groundSpliceAt,
    Fin.snoc_last, Fin.snoc_castSucc]

variable {p q r s i j x A B D S T U C w κ K : M}

theorem groundSplice.inside (hr : groundSplice r p q i A) (hj : belongs j i)
    (ha : belongs j A) (x : M) : graphAt r j x ↔ graphAt q j x := by
  rw [hr.2 j hj x]
  simp only [groundSpliceAt,ha,true_and,not_true_eq_false,false_and,or_false]

theorem groundSplice.outside (hr : groundSplice r p q i A) (hj : belongs j i)
    (ha : ¬ belongs j A) (x : M) : graphAt r j x ↔ graphAt p j x := by
  rw [hr.2 j hj x]
  simp only [groundSpliceAt,ha,false_and,not_false_eq_true,true_and,false_or]

variable [M ⊨ ZFC.theory]

theorem groundSplice.unique (hr : groundSplice r p q i A) (hs : groundSplice s p q i A) :
    r = s :=
  hr.1.ext hs.1 fun j hj x => (hr.2 j hj x).trans (hs.2 j hj x).symm

theorem ground_splice (hp : functionOn p B) (hq : functionOn q D)
    (hout : ∀ j, belongs j i → ¬ belongs j A → belongs j B)
    (hin : ∀ j, belongs j i → belongs j A → belongs j D) :
    ∃! r, groundSplice r p q i A := by
  let φ : Code 5 := groundSpliceAtF 0 1 2 3 4
  have hφ (j x : M) : φ.Realize default (Fin.snoc (Fin.snoc ![p,q,A] j) x) ↔
      groundSpliceAt p q A j x := realize_groundSpliceAt _ _ _ _ _ _ _
  obtain ⟨Y,r,hr,h⟩ := ground_function i φ ![p,q,A] (fun j hj => by
    simp only [hφ]
    by_cases ha : belongs j A
    · simp only [groundSpliceAt,ha,true_and,not_true_eq_false,false_and,or_false]
      exact hq.entry (hin j hj ha)
    · simp only [groundSpliceAt,ha,false_and,not_false_eq_true,true_and,false_or]
      exact hp.entry (hout j hj ha))
  have he : groundSplice r p q i A :=
    ⟨⟨Y,hr.1⟩,fun j hj x => (h j hj x).trans (hφ j x)⟩
  exact ⟨r,he,fun _ hs => hs.unique he⟩

theorem groundSplice.prefix (hr : groundSplice r p q i A) (hp : groundPrefix p B C)
    (hq : groundPrefix q D C) : groundPrefix r i C := by
  refine ⟨hr.1,?_⟩
  intro j x hx
  rcases (hr.2 j (hr.1.domain hx) x).mp hx with ⟨_,h⟩ | ⟨_,h⟩
  · exact hq.2 j x h
  · exact hp.2 j x h

/-- The support formula includes the intersection with the output domain
even when either input graph has a larger domain. -/
theorem groundSplice.support (hr : groundSplice r p q i A)
    (hp : functionOn p B) (hq : functionOn q D) (hS : groundSupport S p B)
    (hT : groundSupport T q D) (hU : groundSupport U r i) (j : M) :
    belongs j U ↔ belongs j i ∧
      ((belongs j A ∧ belongs j T) ∨ (¬ belongs j A ∧ belongs j S)) := by
  refine (hU j).trans (and_congr_right fun hj => ?_)
  constructor
  · rintro ⟨x,hx,hne⟩
    rcases (hr.2 j hj x).mp hx with ⟨ha,h⟩ | ⟨ha,h⟩
    · exact .inl ⟨ha,(hT j).mpr ⟨hq.domain h,x,h,hne⟩⟩
    · exact .inr ⟨ha,(hS j).mpr ⟨hp.domain h,x,h,hne⟩⟩
  · rintro (⟨ha,ht⟩ | ⟨ha,hs⟩)
    · obtain ⟨_,x,hx,hne⟩ := (hT j).mp ht
      exact ⟨x,(hr.inside hj ha x).mpr hx,hne⟩
    · obtain ⟨_,x,hx,hne⟩ := (hS j).mp hs
      exact ⟨x,(hr.outside hj ha x).mpr hx,hne⟩

theorem groundSplice.initial (hr : groundSplice r p q i A)
    (hq : functionOn q A) (ha : isSubset A i) : groundRestriction q r A := by
  refine ⟨hq,?_⟩
  obtain ⟨_,hq⟩ := hq
  intro z hz
  obtain ⟨j,hj,x,_,hpair⟩ := hq.1 z hz
  exact (graphAt_iff hpair r).mp ((hr.inside (ha j hj) hj x).mpr ⟨z,hz,hpair⟩)

theorem groundSplice.restrict (hr : groundSplice r p q i A)
    (hs : groundRestriction s r B) (hb : isSubset B i) : groundSplice s p q B A :=
  ⟨hs.1,fun j hj x => (hs.at_iff hr.1 hj x).trans (hr.2 j (hb j hj) x)⟩

/-- Restriction to a subdomain of the replaced part agrees with restriction
of the replacing graph, as equality of internal graphs. -/
theorem groundSplice.restrict_inside (hr : groundSplice r p q i A)
    (hs : groundRestriction s r B) (hb : isSubset B i) (ha : isSubset B A) :
    groundRestriction s q B := by
  refine ⟨hs.1,?_⟩
  intro z hz
  obtain ⟨_,hf⟩ := hs.1
  obtain ⟨j,hj,x,_,hpair⟩ := hf.1 z hz
  exact (graphAt_iff hpair q).mp
    (((hr.restrict hs hb).inside hj (ha j hj) x).mp ⟨z,hz,hpair⟩)

theorem groundSplice.history (hr : groundSplice r p q i A) (hw : omegaSet w)
    (hp : groundHistory p B C w) (hq : groundHistory q D C w) :
    groundHistory r i C w := by
  obtain ⟨hp,S,hS,hs⟩ := hp
  obtain ⟨hq,T,hT,ht⟩ := hq
  obtain ⟨U,hU,_⟩ := ground_support r i
  refine ⟨hr.prefix hp hq,U,hU,embeds_union_omega hw ht hs ?_⟩
  intro j hj
  exact ((hr.support hp.1 hq.1 hS hT hU j).mp hj).2.imp And.right And.right

/-- General pasting, with no closure assumption on the supports. -/
theorem groundHistory.paste (hp : groundHistory p B C w) (hq : groundHistory q D C w)
    (hw : omegaSet w) (hout : ∀ j, belongs j i → ¬ belongs j A → belongs j B)
    (hin : ∀ j, belongs j i → belongs j A → belongs j D) :
    ∃! r, groundSplice r p q i A ∧ groundHistory r i C w := by
  obtain ⟨r,hr,hu⟩ := ground_splice hp.1.1 hq.1.1 hout hin
  exact ⟨r,⟨hr,hr.history hw hp hq⟩,fun _ h => hu _ h.1⟩

theorem groundHistory.splice (hp : groundHistory p i C w) (hq : groundHistory q i C w)
    (hw : omegaSet w) (A : M) :
    ∃! r, groundSplice r p q i A ∧ groundHistory r i C w :=
  hp.paste hq hw (fun _ hj _ => hj) (fun _ hj _ => hj)

/-- Replace the first A coordinates of p by the shorter history q. -/
theorem groundHistory.replace (hp : groundHistory p i C w) (hq : groundHistory q A C w)
    (hw : omegaSet w) (ha : isSubset A i) :
    ∃! r, groundSplice r p q i A ∧ groundHistory r i C w ∧ groundRestriction q r A := by
  obtain ⟨r,⟨hr,hh⟩,_⟩ := hp.paste hq hw (i := i) (A := A)
    (fun _ hj _ => hj) (fun _ _ hj => hj)
  exact ⟨r,⟨hr,hh,hr.initial hq.1.1 ha⟩,fun _ h => h.1.unique hr⟩

/-- Extend to a larger domain with blank letters and keep the exact support. -/
theorem groundHistory.extend (hq : groundHistory q A C w) (hw : omegaSet w)
    (hC : groundAlphabet κ K C) (hi : isSubset i κ) (ha : isSubset A i) :
    ∃! r, groundHistory r i C w ∧ groundRestriction q r A ∧
      (∀ j x, ¬ belongs j A → graphAt r j x → isEmptySet x) ∧
      ∀ S, groundSupport S q A → groundSupport S r i := by
  obtain ⟨p,⟨hp,hb⟩,_⟩ := hC.blankHistory hi w
  obtain ⟨r,⟨hr,hh,hqr⟩,_⟩ := hp.replace hq hw ha
  have he (j x : M) (hj : ¬ belongs j A) (hx : graphAt r j x) : isEmptySet x :=
    hb.2 j x ((hr.outside (hr.1.domain hx) hj x).mp hx)
  refine ⟨r,⟨hh,hqr,he,?_⟩,?_⟩
  · intro S hS j
    refine (hS j).trans ⟨?_,?_⟩
    · rintro ⟨hj,x,hx,hn⟩
      exact ⟨ha j hj,x,hx.mono hqr.2,hn⟩
    · rintro ⟨hj,x,hx,hn⟩
      have hja : belongs j A := by
        by_contra hna
        exact hn (he j x hna hx)
      exact ⟨hja,x,(hr.inside hj hja x).mp hx,hn⟩
  · rintro s ⟨hs,hqs,he',_⟩
    apply hs.1.1.ext hr.1
    intro j hj x
    by_cases hja : belongs j A
    · exact (hqs.at_iff hs.1.1 hja x).symm.trans (hqr.at_iff hr.1 hja x)
    obtain ⟨y,hy,_⟩ := hs.1.1.entry hj
    obtain ⟨z,hz,_⟩ := hr.1.entry hj
    exact ⟨fun hx => (he j z hja hz).unique (he' j x hja hx) ▸ hz,
      fun hx => (he' j y hja hy).unique (he j x hja hx) ▸ hy⟩

/-- A history on one coordinate with a prescribed letter. -/
theorem groundHistory.singleton (hw : omegaSet w) (ha : singletonSet A j)
    (hB : graphAt C j B) (hx : belongs x B) :
    ∃ q, groundHistory q A C w ∧ graphAt q j x := by
  obtain ⟨e,he,_⟩ := hw.1.1
  have hi : embeds A w := by
    refine ground_injection A w (sameF 2 0) ![e] (fun _ z => z = e)
      (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨e,rfl,fun _ h => h⟩)
      (fun _ _ _ h => h.symm ▸ he) ?_
    exact fun u hu v hv _ _ _ => ((ha u).mp hu).trans ((ha v).mp hv).symm
  obtain ⟨D,q,hq,h⟩ := ground_function A (sameF 2 0) ![x] (fun _ _ => by
    change ∃! y, y = x
    exact ⟨x,rfl,fun _ h => h⟩)
  have hf : functionOn q A := ⟨D,hq.1⟩
  have hj := (ha j).mpr rfl
  obtain ⟨S,hS,_⟩ := ground_support q A
  refine ⟨q,⟨⟨hf,?_⟩,S,hS,embeds.of_subset hS.subset hi⟩,(h j hj x).mpr rfl⟩
  intro u y hy
  have hu := hf.domain hy
  obtain rfl := (ha u).mp hu
  have he : y = x := (h u hu y).mp hy
  exact ⟨B,hB,he.symm ▸ hx⟩

/-- At a successor the history is determined by its prefix and final letter. -/
theorem groundHistory.append (hp : groundHistory p i C w) (hw : omegaSet w)
    (hs : isSuccessor i j) (hB : graphAt C i B) (hx : belongs x B) :
    ∃! r, groundHistory r j C w ∧ groundRestriction p r i ∧ graphAt r i x := by
  obtain ⟨A,hA⟩ := doubleton_exists i i
  have ha := singleton_iff.mpr hA
  obtain ⟨q,hq,hqx⟩ := groundHistory.singleton hw ha hB hx
  have hout (u : M) (hu : belongs u j) (hn : ¬ belongs u i) : belongs u A :=
    (ha u).mpr (((hs u).mp hu).resolve_left hn)
  obtain ⟨r,⟨hr,hh⟩,_⟩ := hq.paste hp hw hout (fun _ _ h => h)
  have hpr := hr.initial hp.1.1 (fun u hu => (hs u).mpr (.inl hu))
  have hrx := (hr.outside ((hs i).mpr (.inr rfl)) (ground_not_self i) x).mpr hqx
  refine ⟨r,⟨hh,hpr,hrx⟩,?_⟩
  rintro s ⟨h',hps,hsx⟩
  apply h'.1.1.ext hr.1
  intro u hu y
  rcases (hs u).mp hu with hu | rfl
  · exact (hps.at_iff h'.1.1 hu y).symm.trans (hpr.at_iff hr.1 hu y)
  · exact ⟨fun hy => h'.1.1.single hsx hy ▸ hrx,fun hy => hr.1.single hrx hy ▸ hsx⟩

end Michael.Internal
