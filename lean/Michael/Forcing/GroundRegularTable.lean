module

public import Michael.Forcing.GroundRegularMembers
public import Michael.Forcing.GroundHistoryOrder

/-!
# A comparison table from a named order

The decoder of a letter supplies a coordinate graph. Its realizing names
can differ, but agree under forced equality. The table is specified by
exact membership, so its output is unique even outside the triples
queried by the iteration.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q Z m J C U K i b d Y t p x y u v : M}

def groundRegularDecodes (P R Q d x u : M) : Prop :=
  ∃ f, graphAt d x f ∧ groundRegularRealizes P R Q f u

def groundRegularDecodesF (P R Q d x u : Fin n) : Code n :=
  exQ (graphAtF d.castSucc x.castSucc (Fin.last n) ⊓
    groundRegularRealizesF P.castSucc R.castSucc Q.castSucc (Fin.last n) u.castSucc)

theorem realize_groundRegularDecodes (P R Q d x u : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularDecodesF P R Q d x u).Realize a v ↔
      groundRegularDecodes (v P) (v R) (v Q) (v d) (v x) (v u) := by
  simp only [groundRegularDecodesF,groundRegularDecodes,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_groundRegularRealizes,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRegularTest (P R Q Z d p x y : M) : Prop :=
  ∃ u v, groundRegularDecodes P R Q d x u ∧ groundRegularDecodes P R Q d y v ∧
    groundForcedGraph P R p Z u v

def groundRegularTestF (P R Q Z d p x y : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let u := (Fin.last n).castSucc
  let v := Fin.last (n+1)
  exQ (exQ (groundRegularDecodesF (l P) (l R) (l Q) (l d) (l x) u ⊓
    (groundRegularDecodesF (l P) (l R) (l Q) (l d) (l y) v ⊓
      groundForcedGraphF (l P) (l R) (l p) (l Z) u v)))

theorem realize_groundRegularTest (P R Q Z d p x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularTestF P R Q Z d p x y).Realize a v ↔
      groundRegularTest (v P) (v R) (v Q) (v Z) (v d) (v p) (v x) (v y) := by
  simp only [groundRegularTestF,groundRegularTest,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundRegularDecodes,realize_groundForcedGraph,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRegularRow (P R Q Z d Y a : M) : Prop :=
  ∃ p, belongs p P ∧ ∃ x, belongs x Y ∧ ∃ y, belongs y Y ∧
    groundRegularTest P R Q Z d p x y ∧ ∃ z, pairCode z x y ∧ pairCode a p z

def groundRegularRowF (P R Q Z d Y a : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let p := (Fin.last n).castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc
  let y := Fin.last (n+2)
  let z := Fin.last (n+3)
  exQ (belongsF (Fin.last n) P.castSucc ⊓
    exQ (belongsF (Fin.last (n+1)) Y.castSucc.castSucc ⊓
      exQ (belongsF y (l Y) ⊓
        (groundRegularTestF (l P) (l R) (l Q) (l Z) (l d) p x y ⊓
          exQ (pairCodeF z x.castSucc y.castSucc ⊓ pairCodeF (l a).castSucc p.castSucc z)))))

theorem realize_groundRegularRow (P R Q Z d Y r : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularRowF P R Q Z d Y r).Realize a v ↔
      groundRegularRow (v P) (v R) (v Q) (v Z) (v d) (v Y) (v r) := by
  simp only [groundRegularRowF,groundRegularRow,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_pairCode,realize_groundRegularTest,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRegularTable (P R Q Z d Y t : M) : Prop :=
  ∀ a, belongs a t ↔ groundRegularRow P R Q Z d Y a

def groundRegularTableF (P R Q Z d Y t : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) t.castSucc)
    (groundRegularRowF P.castSucc R.castSucc Q.castSucc Z.castSucc
      d.castSucc Y.castSucc (Fin.last n)))

theorem realize_groundRegularTable (P R Q Z d Y t : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularTableF P R Q Z d Y t).Realize a v ↔
      groundRegularTable (v P) (v R) (v Q) (v Z) (v d) (v Y) (v t) := by
  simp only [groundRegularTableF,groundRegularTable,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,realize_belongs,realize_groundRegularRow,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundRegularDecodes.name (h : groundRegularDecodes P R Q d x u) :
    groundName P u := by
  obtain ⟨_,_,hu⟩ := h
  exact hu.1

theorem groundRegularDecodes.mem (h : groundRegularDecodes P R Q d x u)
    (hp : belongs p P) : groundForceMem P R p u Q := by
  obtain ⟨_,_,hu⟩ := h
  exact hu.2.1 p hp

theorem groundRegularReader.decodes (hd : groundRegularReader U K i b Y d)
    (hu : groundRegularMembers P R Q J C U) (hx : belongs x Y) :
    ∃ u, groundRegularDecodes P R Q d x u := by
  obtain ⟨f,hf,hxf,_⟩ := hd.1.1.2 x hx
  obtain ⟨_,u,he⟩ := (hu f).mp hf
  exact ⟨u,f,hxf,he⟩

variable [M ⊨ ZFC.theory]

theorem ground_regular_table (P R Q Z d Y : M) : ∃! t, groundRegularTable P R Q Z d Y t := by
  obtain ⟨B,hB⟩ := ground_pair_bound Y Y
  obtain ⟨D,hD⟩ := ground_pair_bound P B
  obtain ⟨t,ht⟩ := ground_separate D (groundRegularRowF 0 1 2 3 4 5 6) ![P,R,Q,Z,d,Y]
  simp only [realize_groundRegularRow] at ht
  have h : groundRegularTable P R Q Z d Y t := by
    intro a
    refine (ht a).trans ⟨And.right,fun ha => ⟨?_,ha⟩⟩
    obtain ⟨p,hp,x,hx,y,hy,_,z,hz,ha⟩ := ha
    exact hD p hp z (hB x hx y hy z hz) a ha
  exact ⟨t,h,fun _ h' => extensionality fun a => (h' a).trans (h a).symm⟩

theorem groundRegularTable.at_iff (ht : groundRegularTable P R Q Z d Y t)
    (hp : belongs p P) (hx : belongs x Y) (hy : belongs y Y) :
    atomLookup t p x y ↔ groundRegularTest P R Q Z d p x y := by
  constructor
  · rintro ⟨z,hz,a,ha,hpair⟩
    obtain ⟨_,_,_,_,_,_,h,_,hz',hpair'⟩ := (ht a).mp ha
    obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
    obtain ⟨rfl,rfl⟩ := hz.inj hz'
    exact h
  · intro h
    obtain ⟨z,hz⟩ := pairCode_exists x y
    obtain ⟨a,ha⟩ := pairCode_exists p z
    exact ⟨z,hz,a,(ht a).mpr ⟨p,hp,x,hx,y,hy,h,z,hz,ha⟩,ha⟩

theorem groundRegularDecodes.eq (h : groundRegularDecodes P R Q d x u)
    (h' : groundRegularDecodes P R Q d x v) (ho : preorderOn P R)
    (hj : groundChildren J Q) (hu : groundRegularMembers P R Q J C U)
    (hd : groundRegularReader U K i b Y d) (hp : belongs p P) :
    groundForceEq P R p u v := by
  obtain ⟨f,hf,hu'⟩ := h
  obtain ⟨g,hg,hv'⟩ := h'
  have hx := (show functionOn d Y from ⟨U,hd.1.1⟩).domain hf
  obtain rfl := hd.1.1.single hx hf hg
  exact hu'.eq hv' ho hj ⟨C,((hu f).mp (hd.1.1.value hx hf)).1⟩ hp

/-- Any two representatives of the letters yield exactly the same test. -/
theorem groundRegularTable.compare_iff (ht : groundRegularTable P R Q Z d Y t)
    (ho : preorderOn P R) (hz : groundName P Z)
    (hj : groundChildren J Q) (hu : groundRegularMembers P R Q J C U)
    (hd : groundRegularReader U K i b Y d) (hp : belongs p P)
    (hx : belongs x Y) (hy : belongs y Y) (hxu : groundRegularDecodes P R Q d x u)
    (hyv : groundRegularDecodes P R Q d y v) :
    atomLookup t p x y ↔ groundForcedGraph P R p Z u v := by
  rw [ht.at_iff hp hx hy]
  refine ⟨?_,fun h => ⟨u,v,hxu,hyv,h⟩⟩
  rintro ⟨u',v',hu',hv',h⟩
  exact h.congr ho hp hz hu'.name hv'.name hxu.name hyv.name
    (hu'.eq hxu ho hj hu hd hp) (hv'.eq hyv ho hj hu hd hp)

theorem groundRegularTable.regular (ht : groundRegularTable P R Q Z d Y t)
    (ho : preorderOn P R) (hz : groundName P Z)
    (hj : groundChildren J Q) (hc : groundRegularCarrier P R C)
    (hu : groundRegularMembers P R Q J C U) (hd : groundRegularReader U K i b Y d)
    (hx : belongs x Y) (hy : belongs y Y) :
    ∃! A, belongs A C ∧ ∀ p, belongs p P → (belongs p A ↔ atomLookup t p x y) := by
  obtain ⟨u,hu'⟩ := hd.decodes hu hx
  obtain ⟨v,hv'⟩ := hd.decodes hu hy
  obtain ⟨A,⟨ha,h⟩,he⟩ := groundForcedGraph.regular ho hc hz hu'.name hv'.name
  have heq (p : M) (hp : belongs p P) := ht.compare_iff ho hz hj hu hd hp hx hy hu' hv'
  exact ⟨A,⟨ha,fun p hp => (h p hp).trans (heq p hp).symm⟩,
    fun B hb => he B ⟨hb.1,fun p hp => (hb.2 p hp).trans (heq p hp)⟩⟩

/-- All four comparison laws follow from the forced order. The table
uses the chosen representatives only in this proof of its equations. -/
theorem groundRegularTable.laws {T α L ω κ : M} (ht : groundRegularTable P R Q Z d Y t)
    (ho : preorderOn P R) (hz : groundRegularOrder P R Q Z m)
    (hj : groundChildren J Q) (hu : groundRegularMembers P R Q J C U)
    (hd : groundRegularReader U K i b Y d) (hb : groundRegularRealizes P R Q b m)
    (hl : groundAlphabet κ K L) (hy : graphAt L α Y) (hh : groundHistories P α L ω)
    (hr : groundHistoryOrder R P T α) : groundTableLaws t T α L ω := by
  intro p hp Y' hy' x hx
  obtain rfl := hl.1.single hy hy'
  have hp' := (hh p).mpr hp
  obtain ⟨u,hxu⟩ := hd.decodes hu hx
  have he {y v : M} (hy : belongs y Y) (hv : groundRegularDecodes P R Q d y v) :=
    ht.compare_iff ho hz.2.1 hj hu hd hp' hx hy hxu hv
  refine ⟨(he hx hxu).mpr (hz.refl ho hp' hxu.name (hxu.mem hp')),?_,?_,?_⟩
  · intro e he'
    have hey := hl.blank he' hy
    have hem : groundRegularDecodes P R Q d e m := ⟨b,hd.read_blank hey he',hb⟩
    exact (he hey hem).mpr (hz.top ho hp' hxu.name (hxu.mem hp'))
  · intro y z hyy hzy hxy hyz
    obtain ⟨v,hyv⟩ := hd.decodes hu hyy
    obtain ⟨w,hzw⟩ := hd.decodes hu hzy
    exact (he hzy hzw).mpr (hz.trans ho hp' hxu.name hyv.name hzw.name
      ((he hyy hyv).mp hxy)
      ((ht.compare_iff ho hz.2.1 hj hu hd hp' hyy hzy hyv hzw).mp hyz))
  · intro q y hq hyy hpq hxy
    have hq' := (hh q).mpr hq
    obtain ⟨v,hyv⟩ := hd.decodes hu hyy
    have h := (ht.compare_iff ho hz.2.1 hj hu hd hq' hx hyy hxu hyv).mp hxy
    exact (he hyy hyv).mpr (groundForces.strengthen h ho
      ((hr.at_iff p q).mpr ⟨hp',hq',hpq⟩))

end Michael.Internal
