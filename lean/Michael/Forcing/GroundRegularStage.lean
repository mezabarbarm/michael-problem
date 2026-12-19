module

public import Michael.Forcing.GroundRegularTable

/-!
# A local step of the iteration from a bounded named order

For fixed names Q, Z, m of a forced order and fixed injection i of the
children of Q into K, the stage predicate has a unique output table.
The regular algebra, all coordinate codes, the code of the greatest
member, and the decoder are witnesses in M.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q Z m K Y i t J C U b d κ L α ω T : M}

def groundRegularStage (P R Q Z m K Y i t : M) : Prop :=
  groundRegularOrder P R Q Z m ∧ ∃ J C U b d,
    groundChildren J Q ∧ injectiveGraph i J K ∧ groundRegularCarrier P R C ∧
    groundRegularMembers P R Q J C U ∧ belongs b U ∧ groundRegularRealizes P R Q b m ∧
    groundRegularReader U K i b Y d ∧ groundRegularTable P R Q Z d Y t

def groundRegularStageF (P R Q Z m K Y i t : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc
  let J := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let C := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let U := (Fin.last (n+2)).castSucc.castSucc
  let b := (Fin.last (n+3)).castSucc
  let d := Fin.last (n+4)
  groundRegularOrderF P R Q Z m ⊓ exQ (exQ (exQ (exQ (exQ
    (groundChildrenF J (l Q) ⊓ (injectiveGraphF (l i) J (l K) ⊓
      (groundRegularCarrierF (l P) (l R) C ⊓
       (groundRegularMembersF (l P) (l R) (l Q) J C U ⊓ (belongsF b U ⊓
        (groundRegularRealizesF (l P) (l R) (l Q) b (l m) ⊓
         (groundRegularReaderF U (l K) (l i) b (l Y) d ⊓
          groundRegularTableF (l P) (l R) (l Q) (l Z) d (l Y) (l t))))))))))))

theorem realize_groundRegularStage (P R Q Z m K Y i t : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularStageF P R Q Z m K Y i t).Realize a v ↔
      groundRegularStage (v P) (v R) (v Q) (v Z) (v m) (v K) (v Y) (v i) (v t) := by
  simp only [groundRegularStageF,groundRegularStage,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundRegularOrder,realize_groundChildren,
    realize_injectiveGraph,realize_groundRegularCarrier,realize_groundRegularMembers,
    realize_belongs,realize_groundRegularRealizes,realize_groundRegularReader,
    realize_groundRegularTable,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundRegularStage.unique {t' : M} (h : groundRegularStage P R Q Z m K Y i t)
    (h' : groundRegularStage P R Q Z m K Y i t') : t = t' := by
  obtain ⟨hz,J,C,U,b,d,hj,_,hc,hu,hb,hm,hd,ht⟩ := h
  obtain ⟨_,J',C',U',b',d',hj',_,hc',hu',hb',hm',hd',ht'⟩ := h'
  obtain rfl := (ground_children hz.1).unique hj hj'
  obtain rfl := (ground_regular_carrier P R).unique hc hc'
  obtain rfl := (ground_regular_members P R Q J C).unique hu hu'
  obtain rfl := hm.unique_code hm' (J := J) ⟨C,((hu b).mp hb).1⟩ ⟨C,((hu b').mp hb').1⟩
  obtain rfl := hd.unique hd'
  exact (ground_regular_table P R Q Z d Y).unique ht ht'

theorem ground_regular_stage {X E : M} (ho : preorderOn P R)
    (hz : groundRegularOrder P R Q Z m) (hj : groundChildren J Q)
    (hi : injectiveGraph i J K) (hp : isSubset P X) (he : powerSet E X)
    (hy : groundLetters Y K E) : ∃! t, groundRegularStage P R Q Z m K Y i t := by
  obtain ⟨C,hc,_⟩ := ground_regular_carrier P R
  obtain ⟨U,hu,_⟩ := ground_regular_members P R Q J C
  obtain ⟨b,⟨hb,hm⟩,_⟩ := hu.code ho hz.1 hj hc hz.2.2.1 (fun _ => hz.greatest ho)
  obtain ⟨d,hd,_⟩ := hc.reader hp he hy hi (fun f hf => ((hu f).mp hf).1) hb
  obtain ⟨t,ht,_⟩ := ground_regular_table P R Q Z d Y
  have h : groundRegularStage P R Q Z m K Y i t :=
    ⟨hz,J,C,U,b,d,hj,hi,hc,hu,hb,hm,hd,ht⟩
  exact ⟨t,h,fun _ h' => h'.unique h⟩

theorem groundRegularStage.laws (h : groundRegularStage P R Q Z m K Y i t)
    (ho : preorderOn P R) (hl : groundAlphabet κ K L) (hy : graphAt L α Y)
    (hh : groundHistories P α L ω) (hr : groundHistoryOrder R P T α) :
    groundTableLaws t T α L ω := by
  obtain ⟨hz,_,_,_,_,_,hj,_,_,hu,_,hm,hd,ht⟩ := h
  exact ht.laws ho hz hj hu hd hm hl hy hh hr

/-- The local existence and uniqueness obligation for the history recursion,
once a named order and an injection for its child set have been supplied. -/
theorem groundRegularOrder.stage (hz : groundRegularOrder P R Q Z m)
    (ho : preorderOn P R) (hj : groundChildren J Q) (hi : injectiveGraph i J K)
    (hl : groundAlphabet κ K L) (hκ : ordinalSet κ) (ha : belongs α κ)
    (hy : graphAt L α Y) (hh : groundHistories P α L ω) (hr : groundHistoryOrder R P T α) :
    ∃! t, groundRegularStage P R Q Z m K Y i t ∧ groundTableLaws t T α L ω := by
  obtain ⟨Y',hg,X,E,hx,he,hy'⟩ := hl.coordinate hκ ha
  obtain rfl := hl.1.single hy hg
  obtain ⟨t,ht,_⟩ := ground_regular_stage ho hz hj hi (hh.subset hx) he hy'
  exact ⟨t,⟨ht,ht.laws ho hl hy hh hr⟩,fun _ h' => h'.1.unique ht⟩

theorem groundRegularStage.regular {x y : M} (h : groundRegularStage P R Q Z m K Y i t)
    (ho : preorderOn P R) (hx : belongs x Y) (hy : belongs y Y) :
    ∃! A, groundRegular P R A ∧ ∀ p, belongs p P → (belongs p A ↔ atomLookup t p x y) := by
  obtain ⟨hz,_,C,_,_,_,hj,_,hc,hu,_,_,hd,ht⟩ := h
  have h := ht.regular ho hz.2.1 hj hc hu hd hx hy
  simp only [show ∀ A, belongs A C ↔ groundRegular P R A from hc] at h
  exact h

/-- Every pair of total names admits letters whose comparison agrees at
all conditions with the forced comparison of those names. -/
theorem groundRegularStage.compare {u v : M} (h : groundRegularStage P R Q Z m K Y i t)
    (ho : preorderOn P R) (hu : groundName P u) (hv : groundName P v)
    (huQ : ∀ p, belongs p P → groundForceMem P R p u Q)
    (hvQ : ∀ p, belongs p P → groundForceMem P R p v Q) :
    ∃ x, belongs x Y ∧ ∃ y, belongs y Y ∧
      ∀ p, belongs p P → (atomLookup t p x y ↔ groundForcedGraph P R p Z u v) := by
  obtain ⟨hz,_,_,_,_,_,hj,_,hc,hU,_,_,hd,ht⟩ := h
  obtain ⟨f,⟨hf,hfu⟩,_⟩ := hU.code ho hz.1 hj hc hu huQ
  obtain ⟨g,⟨hg,hgv⟩,_⟩ := hU.code ho hz.1 hj hc hv hvQ
  obtain ⟨x,hx,hxf⟩ := hd.1.2 f hf
  obtain ⟨y,hy,hyg⟩ := hd.1.2 g hg
  exact ⟨x,hx,y,hy,fun _ hp => ht.compare_iff ho hz.2.1 hj hU hd hp hx hy
    ⟨f,hxf,hfu⟩ ⟨g,hyg,hgv⟩⟩

end Michael.Internal
