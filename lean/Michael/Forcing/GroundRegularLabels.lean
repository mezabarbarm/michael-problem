module

public import Michael.Forcing.GroundRegularStage
public import Michael.Forcing.GroundProduct

/-!
# Dense decisions of bounded labels for the internal comparison table

A label records forced equality to a particular child of the carrier.
Several labels may apply at once. Equal labels give interchangeable
letters for the purposes of forcing comparisons.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q Z m d i t K Y L x p q k y : M}

def groundRegularLabels (P R K Y L t : M) : Prop :=
  (∀ x, belongs x Y → ∀ p, belongs p P → ∃ q, graphAt R q p ∧
    ∃ k, belongs k K ∧ atomLookup L q x k) ∧
  (∀ x p q k, graphAt R q p → atomLookup L p x k → atomLookup L q x k) ∧
  ∀ x y p k, atomLookup L p x k → atomLookup L p y k →
    ∀ z, belongs z Y → (atomLookup t p z x ↔ atomLookup t p z y)

def groundRegularLabelsF (P R K Y L t : Fin n) : Code n :=
  let a := Fin.last n
  let b := Fin.last (n+1)
  let c := Fin.last (n+2)
  let e := Fin.last (n+3)
  let f := Fin.last (n+4)
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let x := a.castSucc.castSucc.castSucc
  let h := b.castSucc.castSucc
  let dense := allQ (impQ (belongsF a Y.castSucc)
    (allQ (impQ (belongsF b P.castSucc.castSucc)
      (exQ (graphAtF R.castSucc.castSucc.castSucc c b.castSucc ⊓
        exQ (belongsF e (l K) ⊓ atomLookupF (l L) c.castSucc x e))))))
  let persist := allQ (allQ (allQ (allQ (impQ (graphAtF (l R) c.castSucc h)
    (impQ (atomLookupF (l L) h x e) (atomLookupF (l L) c.castSucc x e))))))
  let same := allQ (allQ (allQ (allQ (impQ (atomLookupF (l L) c.castSucc x e)
    (impQ (atomLookupF (l L) c.castSucc h e) (allQ (impQ (belongsF f (l Y).castSucc)
      (iffQ (atomLookupF (l t).castSucc c.castSucc.castSucc f x.castSucc)
        (atomLookupF (l t).castSucc c.castSucc.castSucc f h.castSucc)))))))))
  dense ⊓ (persist ⊓ same)

theorem realize_groundRegularLabels (P R K Y L t : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularLabelsF P R K Y L t).Realize a v ↔
      groundRegularLabels (v P) (v R) (v K) (v Y) (v L) (v t) := by
  simp only [groundRegularLabelsF,groundRegularLabels,allQ,exQ,iffQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    realize_atomLookup,Fin.snoc_last,Fin.snoc_castSucc]

theorem groundRegularLabels.dense (h : groundRegularLabels P R K Y L t)
    (hx : belongs x Y) (hp : belongs p P) :
    ∃ q, graphAt R q p ∧ ∃ k, belongs k K ∧ atomLookup L q x k :=
  h.1 x hx p hp

theorem groundRegularLabels.mono (h : groundRegularLabels P R K Y L t)
    (hqp : graphAt R q p) (hx : atomLookup L p x k) : atomLookup L q x k :=
  h.2.1 x p q k hqp hx

theorem groundRegularLabels.same (h : groundRegularLabels P R K Y L t)
    (hx : atomLookup L p x k) (hy : atomLookup L p y k) {z : M} (hz : belongs z Y) :
    atomLookup t p z x ↔ atomLookup t p z y :=
  h.2.2 x y p k hx hy z hz

def groundRegularLabel (P R Q d i p x k : M) : Prop :=
  ∃ u z, groundRegularDecodes P R Q d x u ∧ graphAt i z k ∧ groundForceEq P R p u z

def groundRegularLabelF (P R Q d i p x k : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let u := (Fin.last n).castSucc
  let z := Fin.last (n+1)
  exQ (exQ (groundRegularDecodesF (l P) (l R) (l Q) (l d) (l x) u ⊓
    (graphAtF (l i) z (l k) ⊓ groundForceEqF (l P) (l R) (l p) u z)))

theorem realize_groundRegularLabel (P R Q d i p x k : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularLabelF P R Q d i p x k).Realize a v ↔
      groundRegularLabel (v P) (v R) (v Q) (v d) (v i) (v p) (v x) (v k) := by
  simp only [groundRegularLabelF,groundRegularLabel,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundRegularDecodes,realize_graphAt,realize_groundForceEq,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_regular_label_table (P R Q d i K Y : M) :
    ∃ L, ∀ p x k, atomLookup L p x k ↔ belongs p P ∧ belongs x Y ∧ belongs k K ∧
      groundRegularLabel P R Q d i p x k := by
  obtain ⟨B,hB,_⟩ := ground_product Y K
  obtain ⟨L,hL⟩ := ground_graph P B (exQ (exQ (pairCodeF 6 7 8 ⊓
    groundRegularLabelF 0 1 2 3 4 5 7 8))) ![P,R,Q,d,i]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_pairCode,realize_groundRegularLabel] at hL
  refine ⟨L,fun p x k => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,a,ha,hpair⟩
    obtain ⟨_,hp,_,hb,⟨_,_,hz',ht⟩,hpair'⟩ := (hL a).mp ha
    obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
    obtain ⟨rfl,rfl⟩ := hz.inj hz'
    obtain ⟨_,hx,_,hk,hz''⟩ := (hB z).mp hb
    obtain ⟨rfl,rfl⟩ := hz.inj hz''
    exact ⟨hp,hx,hk,ht⟩
  · rintro ⟨hp,hx,hk,ht⟩
    obtain ⟨z,hz⟩ := pairCode_exists x k
    obtain ⟨a,ha⟩ := pairCode_exists p z
    exact ⟨z,hz,a,(hL a).mpr ⟨p,hp,z,(hB z).mpr ⟨x,hx,k,hk,hz⟩,⟨x,k,hz,ht⟩,ha⟩,ha⟩

theorem groundRegularStage.labels (h : groundRegularStage P R Q Z m K Y i t)
    (ho : preorderOn P R) : ∃ L, groundRegularLabels P R K Y L t := by
  obtain ⟨hz,J,C,U,b,d,hj,hi,_,hu,_,_,hd,ht⟩ := h
  obtain ⟨L,hL⟩ := ground_regular_label_table P R Q d i K Y
  refine ⟨L,?_,?_,?_⟩
  · intro x hx p hp
    obtain ⟨u,hxu⟩ := hd.decodes hu hx
    obtain ⟨_,_,_,_,hU,hQ,a,hm⟩ := hxu.mem hp
    obtain ⟨q,hq,hqp,s,_,_,z,hz,he⟩ :=
      (a.2 p hp u hU Q hQ).2.mp hm p hp (ho.1 p hp)
    obtain ⟨k,hk,hzk,_⟩ := hi.1.2 z ((hj z).mpr ⟨s,hz⟩)
    exact ⟨q,hqp,k,hk,(hL q x k).mpr ⟨hq,hx,hk,u,z,hxu,hzk,
      (a.forceEq_iff hq hU (a.1.child_mem hQ hz)).mpr he⟩⟩
  · intro x p q k hqp hx
    obtain ⟨_,hx,hk,u,z,hxu,hzk,he⟩ := (hL p x k).mp hx
    exact (hL q x k).mpr ⟨(ho.2.1 _ _ hqp).1,hx,hk,u,z,hxu,hzk,he.strengthen ho hqp⟩
  · intro x y p k hx hy z hz'
    obtain ⟨hp,hx,_,u,a,hxu,hak,hea⟩ := (hL p x k).mp hx
    obtain ⟨_,hy,_,v,c,hyv,hck,hec⟩ := (hL p y k).mp hy
    obtain rfl := hi.2 _ _ _ ⟨hak,hck⟩
    obtain ⟨w,hzw⟩ := hd.decodes hu hz'
    have he := hea.trans hec.symm ho
    have hw := groundForceEq.refl ho hp hzw.name
    rw [ht.compare_iff ho hz.2.1 hj hu hd hp hz' hx hzw hxu,
      ht.compare_iff ho hz.2.1 hj hu hd hp hz' hy hzw hyv]
    exact ⟨fun h => h.congr ho hp hz.2.1 hzw.name hxu.name hzw.name hyv.name hw he,
      fun h => h.congr ho hp hz.2.1 hzw.name hyv.name hzw.name hxu.name hw he.symm⟩

end Michael.Internal
