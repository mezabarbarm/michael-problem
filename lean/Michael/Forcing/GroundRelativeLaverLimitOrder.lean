module

public import Michael.Forcing.GroundRelativeLaverLimitChain

/-!
# From local thread decisions to the order at the limit

No external generic filter or countability of the ambient model is
needed. To prove s ≤ x after a thread reads x, project s to a later cut.
A putative strengthening incompatible with the corresponding prefix of
x lifts to the limit, where a later thread can be decided. Its value
refines x by internal induction, contradicting incompatibility. The
cofinal cuts detect every coordinate of s ≤ x.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K U γ S L I F A i j k p q s x y z a b V B P R π W D : M}

namespace groundLaverLocalChain

variable (h : groundLaverLocalChain T C w U γ S L I F A)
  (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ)
  (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L)
  (hr : ∀ i p, graphAt F i p → groundRestriction p q i)
include h hS hr

theorem below (hs : graphAt L s q) (hp : graphAt F i p) :
    groundHistoryLE T i s p := by
  intro d hd b x y hb hx hy
  exact ((hS.2.at_iff _ _).mp hs).2.2 d (h.sub (h.prefixes.domain hp) d hd)
    b x y hb hx (hy.mono (hr i p hp).2)

omit hr in
theorem monotone (hi : belongs i I) (hread : groundLaverLimitRead A i s x)
    (hz : graphAt L z s) : groundLaverLimitRead A i z x := by
  obtain ⟨V,a,hV,ha,hx⟩ := hread
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hi
  obtain ⟨P,R,π,W,hP,hπ,_,_,_,_,ht⟩ := (h.stage _ _ _ hp hV).witness
  obtain ⟨hz',hs',hle⟩ := (hS.2.at_iff _ _).mp hz
  obtain ⟨b,hb,hzb,_⟩ := hπ.1.2 _ hz'
  have hb' := hπ.2 _ _ hzb
  exact ⟨V,b,hV,hb',ht.1.2.2.1 _ _ _ hx ((hP.2.at_iff _ _).mpr
    ⟨hb,(ht.1.entry hx).1,hle.restrict (h.sub hi) hb' ha⟩)⟩

omit hr in
include hγ in
theorem selected (hi : belongs i I) (hs : belongs s S) (hread : groundLaverLimitRead A i s x) :
    belongs x S ∧ groundHistoryLE T i s x := by
  obtain ⟨V,a,hV,ha,hx⟩ := hread
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hi
  obtain ⟨P,R,π,W,hP,hπ,_,_,hW,_,ht⟩ := (h.stage _ _ _ hp hV).witness
  have hxS := hW _ (ht.1.entry hx).2
  obtain ⟨b,hxb,hab⟩ := ht.1.2.1 _ _ hx
  have hb := hπ.2 _ _ hxb
  refine ⟨hxS,?_⟩
  intro d hd e u v he hu hv
  exact ((hP.2.at_iff _ _).mp hab).2.2 d hd e u v
    (he.nested ha ((hS.1 _).mp hs).1.1 ((hγ.member (h.cuts _ hi)).1 d hd))
    ((ha.at_iff ((hS.1 _).mp hs).1.1 hd u).mpr hu) ((hb.at_iff ((hS.1 _).mp hxS).1.1 hd v).mpr hv)

include hm hγ hγκ

theorem decide (hi : belongs i I) (hs : graphAt L s q) :
    ∃ z x, graphAt L z s ∧ groundLaverLimitRead A i z x ∧ belongs x U := by
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hi
  obtain ⟨V,hV,_⟩ := h.threads.entry hi
  obtain ⟨P,R,π,W,hP,hπ,_,hm',_,hd,ht⟩ := (h.stage _ _ _ hp hV).witness
  have hj := hγ.member (h.cuts _ hi)
  have hpr := hm.restrict hj hγκ (h.sub hi) hP hS hπ
  obtain ⟨hs',hq',_⟩ := (hS.2.at_iff _ _).mp hs
  obtain ⟨a,_,hsa,_⟩ := hπ.1.2 _ hs'
  have hap := hpr.mono hsa ((hπ.at_iff hS.1 hq' _).mpr (hr _ _ hp)) hs
  obtain ⟨b,x,hba,hx⟩ := ht.1.decides hd hap
  obtain ⟨z,hzs,hzb⟩ := hpr.lift hsa hba
  have ho := hm.order hj (fun d e => hγκ _ (h.sub hi d e)) hP
  exact ⟨z,x,hzs,⟨V,b,hV,hπ.2 _ _ hzb,hx⟩,ht.2 _ _ (ho.2.2 _ _ _ hba hap) hx⟩

/-- Separation at a later cut upgrades persistence to a comparison
of the restrictions, before passing to the limit. -/
theorem project_le (hi : belongs i I) (hs : graphAt L s q)
    (hread : groundLaverLimitRead A i s x) (hj : belongs j I) (hij : isSubset i j) :
    groundHistoryLE T j s x := by
  have ho := hm.order hγ hγκ hS
  have hs' := (ho.2.1 _ _ hs).1
  have hx' := (h.selected hγ hS hi ((hS.2.at_iff _ _).mp hs).1 hread).1
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hj
  obtain ⟨V,hV,_⟩ := h.threads.entry hj
  obtain ⟨P,R,π,W,hP,hπ,_,_,_,_,_⟩ := (h.stage _ _ _ hp hV).witness
  have hj' := hγ.member (h.cuts _ hj)
  have hpr := hm.restrict hj' hγκ (h.sub hj) hP hS hπ
  have hsep := hm.separative j hj' (fun d e => hγκ _ (h.sub hj d e)) P R hP
  obtain ⟨a,ha,hsa,_⟩ := hπ.1.2 _ hs'
  obtain ⟨b,hb,hxb,_⟩ := hπ.1.2 _ hx'
  have hab : graphAt R a b := by
    by_contra hnot
    obtain ⟨c,_,hca,hbad⟩ := hsep a b ha hb hnot
    obtain ⟨r,hrs,hrc⟩ := hpr.lift hsa hca
    obtain ⟨t,y,htr,hy,_⟩ := h.decide hm hγ hγκ hS hr hj (ho.2.2 _ _ _ hrs hs)
    have hts := ho.2.2 _ _ _ htr hrs
    have ht' := (ho.2.1 _ _ htr).1
    have hyx := h.persists hγ hS hm hγκ ho ht'
      (fun _ _ hd => h.below hS hr (ho.2.2 _ _ _ hts hs) hd)
      hi (h.monotone hS hi hread hts) hj hij hy
    obtain ⟨d,hd,htd,_⟩ := hπ.1.2 _ ht'
    obtain ⟨e,he,hye,_⟩ := hπ.1.2 _ (ho.2.1 _ _ hyx).1
    have hde := ((hP.2.at_iff _ _).mpr ⟨hd,he,by
      intro l hl g u v hg hu hv
      exact (h.selected hγ hS hj ht' hy).2 l hl g u v (hg.trans (hπ.2 _ _ htd))
        (hu.mono (hπ.2 _ _ htd).2) (hv.mono (hπ.2 _ _ hye).2)⟩)
    have hr' := hm.order hj' (fun d e => hγκ _ (h.sub hj d e)) hP
    exact hbad _ hd (hpr.mono htd hrc htr) (hr'.2.2 _ _ _ hde (hpr.mono hye hxb hyx))
  intro d hd e u v he hu hv
  have ha' := hπ.2 _ _ hsa
  have hb' := hπ.2 _ _ hxb
  exact ((hP.2.at_iff _ _).mp hab).2.2 d hd e u v
    (he.nested ha' ((hS.1 _).mp hs').1.1 (hj'.1 d hd))
    ((ha'.at_iff ((hS.1 _).mp hs').1.1 hd u).mpr hu)
    ((hb'.at_iff ((hS.1 _).mp hx').1.1 hd v).mpr hv)

/-- If the restriction of s reads x at a cut then s itself extends x. -/
theorem le_read (hi : belongs i I) (hs : graphAt L s q)
    (hread : groundLaverLimitRead A i s x) : graphAt L s x := by
  refine (hS.2.at_iff _ _).mpr ⟨((hS.2.at_iff _ _).mp hs).1,(h.selected hγ hS hi ((hS.2.at_iff _ _).mp hs).1 hread).1,?_⟩
  intro d hd
  obtain ⟨j,hj,hdj⟩ := (h.cover d).mp hd
  rcases ground_ordinal_compare (hγ.member (h.cuts _ hi)) (hγ.member (h.cuts _ hj)) with e|e|e
  · exact h.project_le hm hγ hγκ hS hr hi hs hread hj ((hγ.member (h.cuts _ hj)).1 i e) d hdj
  · subst j
    exact (h.selected hγ hS hi ((hS.2.at_iff _ _).mp hs).1 hread).2 d hdj
  · exact (h.selected hγ hS hi ((hS.2.at_iff _ _).mp hs).1 hread).2 d ((hγ.member (h.cuts _ hi)).1 j e d hdj)

/-- Dense realization at the full order, with the selected condition
in the original, fixed hull. -/
theorem realize_cut (hi : belongs i I) (hs : graphAt L s q) :
    ∃ z x, graphAt L z s ∧ groundLaverLimitRead A i z x ∧ belongs x U ∧ graphAt L z x := by
  obtain ⟨z,x,hzs,hread,hx⟩ := h.decide hm hγ hγκ hS hr hi hs
  exact ⟨z,x,hzs,hread,hx,h.le_read hm hγ hγκ hS hr hi
    ((hm.order hγ hγκ hS).2.2 _ _ _ hzs hs) hread⟩

end groundLaverLocalChain

namespace groundLaverLimitChain

variable (h : groundLaverLimitChain T C w U γ S L I F A)
  (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ)
  (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L)
  (hr : ∀ i p, graphAt F i p → groundRestriction p q i)
include h hS hr

theorem below (hs : graphAt L s q) (hp : graphAt F i p) :
    groundHistoryLE T i s p :=
  h.localize.below hS hr hs hp

omit hr in
theorem monotone (hi : belongs i I) (hread : groundLaverLimitRead A i s x)
    (hz : graphAt L z s) : groundLaverLimitRead A i z x :=
  h.localize.monotone hS hi hread hz

omit hr in
include hγ in
theorem selected (hi : belongs i I) (hs : belongs s S) (hread : groundLaverLimitRead A i s x) :
    belongs x S ∧ groundHistoryLE T i s x :=
  h.localize.selected hγ hS hi hs hread

include hm hγ hγκ

theorem decide (hi : belongs i I) (hs : graphAt L s q) :
    ∃ z x, graphAt L z s ∧ groundLaverLimitRead A i z x ∧ belongs x U :=
  h.localize.decide hm hγ hγκ hS hr hi hs

/-- Separation at a later cut upgrades persistence to a comparison
of the restrictions, before passing to the limit. -/
theorem project_le (hi : belongs i I) (hs : graphAt L s q)
    (hread : groundLaverLimitRead A i s x) (hj : belongs j I) (hij : isSubset i j) :
    groundHistoryLE T j s x :=
  h.localize.project_le hm hγ hγκ hS hr hi hs hread hj hij

/-- If the restriction of s reads x at a cut then s itself extends x. -/
theorem le_read (hi : belongs i I) (hs : graphAt L s q)
    (hread : groundLaverLimitRead A i s x) : graphAt L s x :=
  h.localize.le_read hm hγ hγκ hS hr hi hs hread

/-- Dense realization at the full order, with the selected condition
in the original, fixed hull. -/
theorem realize_cut (hi : belongs i I) (hs : graphAt L s q) :
    ∃ z x, graphAt L z s ∧ groundLaverLimitRead A i z x ∧ belongs x U ∧ graphAt L z x :=
  h.localize.realize_cut hm hγ hγκ hS hr hi hs

end groundLaverLimitChain
end Michael.Internal
