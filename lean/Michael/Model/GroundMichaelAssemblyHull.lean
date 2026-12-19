module

public import Michael.Forcing.GroundRelativeLaverLimitAdvance
public import Michael.Model.GroundSumSystems
public import Michael.Model.GroundSumLocalProgram

/-! # Master conditions at arbitrary limits

The old local Laver fusion lemmas assumed that the cuts cover the
whole limit. At a limit of uncountable cofinality that is not available:
the internal countable set of cuts need only cover the coordinates
of the hull below γ. We adapt the local comparison proof to that
strictly weaker requirement. Above the union of the cuts use blank
letters; in the comparison s ≤ x, every active coordinate of the
target x belongs to the hull, since it was read there.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K U γ S L I F A i j k p q s x y z a b V B P R π W D δ : M}

structure groundHullChain (T C w U γ S L I F A : M) : Prop where
  small : embeds I w
  covers : ∀ d, belongs d γ → belongs d U → ∃ j, belongs j I ∧ belongs d j
  cuts : isSubset I γ
  prefixes : functionOn F I
  threads : functionOn A I
  stage : ∀ i p V, graphAt F i p → graphAt A i V → groundLaverLimitStage T C w U S L i p V
  coherent : ∀ i p k q, graphAt F i p → graphAt F k q → belongs i k → isSubset p q
  step : ∀ i j p, belongs i I → graphAt F j p → belongs i j →
    ∃ k, belongs k I ∧ isSubset i k ∧ belongs k j ∧ groundLaverLimitLink T S L A k j p

namespace groundHullChain

variable (h : groundHullChain T C w U γ S L I F A)
include h

omit [M ⊨ ZFC.theory] in
theorem sub (hγ : ordinalSet γ) (hi : belongs i I) : isSubset i γ := hγ.1 i (h.cuts i hi)

theorem history (hp : graphAt F i p) : groundHistory p i C w := by
  obtain ⟨V,hV,_⟩ := h.threads.entry (h.prefixes.domain hp)
  obtain ⟨P,R,π,W,hP,_,hp',_⟩ := (h.stage _ _ _ hp hV).witness
  exact (hP.1 _).mp hp'

theorem concatenate (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ)
    (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L) :
    ∃ q, belongs q S ∧ groundSupported q U ∧ ∀ i p, graphAt F i p → groundRestriction p q i := by
  obtain ⟨δ,hu⟩ := ground_union I
  have ht : isSubset δ γ := by
    intro d hd
    obtain ⟨i,hi,hdi⟩ := (hu d).mp hd
    exact h.sub hγ hi _ hdi
  obtain ⟨r,⟨hr,he⟩,_⟩ := ground_history_chain hm.omega h.small hu h.prefixes
    (fun _ _ hp => h.history hp) (fun _ hi => hγ.member (h.cuts _ hi)) h.coherent
  obtain ⟨q,⟨hq,hrq,hblank,_⟩,_⟩ := hr.extend hm.omega hm.alphabet hγκ ht
  refine ⟨q,(hS.1 _).mpr hq,?_,fun i p hp => (he i p hp).trans hrq⟩
  rintro d ⟨x,hx,hn⟩
  have hd : belongs d δ := by
    by_contra he'
    exact hn (hblank d x he' hx)
  obtain ⟨i,hi,hdi⟩ := (hu d).mp hd
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hi
  obtain ⟨V,hV,_⟩ := h.threads.entry hi
  exact (h.stage i p V hp hV).supported d
    ⟨x,(((he i p hp).trans hrq).at_iff hq.1.1 hdi x).mpr hx,hn⟩

/-- Once a full condition reads x at an earlier cut, each decision
made along the same condition at a later cut must strengthen x. -/
theorem persists (hγ : ordinalSet γ) (hS : groundLayer T C w γ S L)
    (hm : groundMasterSystem T C w κ K U) (hγκ : isSubset γ κ)
    (ho : preorderOn S L) (hs : belongs s S)
    (hbelow : ∀ j p, graphAt F j p → groundHistoryLE T j s p)
    (hi : belongs i I) (hread : groundLaverLimitRead A i s x)
    (hj : belongs j I) (hij : isSubset i j) (hnew : groundLaverLimitRead A j s y) :
    graphAt L y x := by
  obtain ⟨D,hD⟩ := ground_separate I (isSubsetF 0 5 ⊓ exQ (exQ (exQ
    (graphAtF 1 5 6 ⊓ (groundRestrictionF 7 2 5 ⊓ (graphAtF 6 7 8 ⊓ notQ (graphAtF 3 8 4)))))))
    ![i,A,s,L,x]
  simp only [BoundedFormula.realize_inf,exQ,notQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_not,realize_isSubset,realize_graphAt,realize_groundRestriction] at hD
  change ∀ l, belongs l D ↔ belongs l I ∧ isSubset i l ∧
    ∃ V a y, graphAt A l V ∧ groundRestriction a s l ∧ graphAt V a y ∧ ¬ graphAt L y x at hD
  by_contra hbad
  obtain ⟨V,a,hV,ha,hy⟩ := hnew
  obtain ⟨l,hl,hmin⟩ := ground_minimal (show ∃ l, belongs l D from
    ⟨j,(hD j).mpr ⟨hj,hij,V,a,y,hV,ha,hy,hbad⟩⟩)
  obtain ⟨hl',hil,Z,b,t,hZ,hb,ht,hbad'⟩ := (hD l).mp hl
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hl'
  rcases ((hγ.member (h.cuts _ hi)).subset_iff_le (hγ.member (h.cuts _ hl'))).mp hil with e | e
  · obtain ⟨k,hk,hik,hkl,hstep⟩ := h.step i l p hi hp e
    obtain ⟨u,⟨Z',c,hZ',hc,hu⟩,htu⟩ := hstep _ _ hs (hbelow _ _ hp) ⟨Z,b,hZ,hb,ht⟩
    exact hmin k hkl ((hD k).mpr ⟨hk,hik,Z',c,u,hZ',hc,hu,
      fun hux => hbad' (ho.2.2 _ _ _ htu hux)⟩)
  · subst l
    obtain ⟨Z',b',hZ',hb',hx⟩ := hread
    obtain rfl := h.threads.single hZ' hZ
    obtain rfl := hb'.unique ((hS.1 _).mp hs).1.1 hb
    obtain ⟨P,R,π,W,hP,_,_,_,hW,_,hthread⟩ := (h.stage _ _ _ hp hZ).localize.witness
    have hbR := (hm.order (hγ.member (h.cuts _ hi)) (fun d hd => hγκ _ (h.sub hγ hi d hd)) hP).1 _ (hthread.1.entry ht).1
    have htx := hthread.1.2.2.2.1 _ _ _ _ ht hx
      ⟨_,hbR,hbR⟩
    subst t
    exact hbad' (ho.1 x (hW _ (hthread.1.entry hx).2))

variable
  (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ)
  (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L)
  (hr : ∀ i p, graphAt F i p → groundRestriction p q i)
include h hS hr hγ

theorem below (hs : graphAt L s q) (hp : graphAt F i p) :
    groundHistoryLE T i s p := by
  intro d hd b x y hb hx hy
  exact ((hS.2.at_iff _ _).mp hs).2.2 d (h.sub hγ (h.prefixes.domain hp) d hd)
    b x y hb hx (hy.mono (hr i p hp).2)

omit hr in
theorem monotone (hi : belongs i I) (hread : groundLaverLimitRead A i s x)
    (hz : graphAt L z s) : groundLaverLimitRead A i z x := by
  obtain ⟨V,a,hV,ha,hx⟩ := hread
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hi
  obtain ⟨P,R,π,W,hP,hπ,_,_,_,_,ht⟩ := (h.stage _ _ _ hp hV).localize.witness
  obtain ⟨hz',hs',hle⟩ := (hS.2.at_iff _ _).mp hz
  obtain ⟨b,hb,hzb,_⟩ := hπ.1.2 _ hz'
  have hb' := hπ.2 _ _ hzb
  exact ⟨V,b,hV,hb',ht.1.2.2.1 _ _ _ hx ((hP.2.at_iff _ _).mpr
    ⟨hb,(ht.1.entry hx).1,hle.restrict (h.sub hγ hi) hb' ha⟩)⟩

omit hr in

theorem selected (hi : belongs i I) (hs : belongs s S) (hread : groundLaverLimitRead A i s x) :
    belongs x S ∧ groundHistoryLE T i s x := by
  obtain ⟨V,a,hV,ha,hx⟩ := hread
  obtain ⟨p,hp,_⟩ := h.prefixes.entry hi
  obtain ⟨P,R,π,W,hP,hπ,_,_,hW,_,ht⟩ := (h.stage _ _ _ hp hV).localize.witness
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
  obtain ⟨P,R,π,W,hP,hπ,_,hm',_,hd,ht⟩ := (h.stage _ _ _ hp hV).localize.witness
  have hj := hγ.member (h.cuts _ hi)
  have hpr := hm.restrict hj hγκ (h.sub hγ hi) hP hS hπ
  obtain ⟨hs',hq',_⟩ := (hS.2.at_iff _ _).mp hs
  obtain ⟨a,_,hsa,_⟩ := hπ.1.2 _ hs'
  have hap := hpr.mono hsa ((hπ.at_iff hS.1 hq' _).mpr (hr _ _ hp)) hs
  obtain ⟨b,x,hba,hx⟩ := ht.1.decides hd hap
  obtain ⟨z,hzs,hzb⟩ := hpr.lift hsa hba
  have ho := hm.order hj (fun d e => hγκ _ (h.sub hγ hi d e)) hP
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
  obtain ⟨P,R,π,W,hP,hπ,_,_,_,_,_⟩ := (h.stage _ _ _ hp hV).localize.witness
  have hj' := hγ.member (h.cuts _ hj)
  have hpr := hm.restrict hj' hγκ (h.sub hγ hj) hP hS hπ
  have hsep := hm.separative j hj' (fun d e => hγκ _ (h.sub hγ hj d e)) P R hP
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
      (fun _ _ hd => h.below hγ hS hr (ho.2.2 _ _ _ hts hs) hd)
      hi (h.monotone hγ hS hi hread hts) hj hij hy
    obtain ⟨d,hd,htd,_⟩ := hπ.1.2 _ ht'
    obtain ⟨e,he,hye,_⟩ := hπ.1.2 _ (ho.2.1 _ _ hyx).1
    have hde := ((hP.2.at_iff _ _).mpr ⟨hd,he,by
      intro l hl g u v hg hu hv
      exact (h.selected hγ hS hj ht' hy).2 l hl g u v (hg.trans (hπ.2 _ _ htd))
        (hu.mono (hπ.2 _ _ htd).2) (hv.mono (hπ.2 _ _ hye).2)⟩)
    have hr' := hm.order hj' (fun d e => hγκ _ (h.sub hγ hj d e)) hP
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
    (hread : groundLaverLimitRead A i s x) (hxu : belongs x U) : graphAt L s x := by
  refine (hS.2.at_iff _ _).mpr ⟨((hS.2.at_iff _ _).mp hs).1,(h.selected hγ hS hi ((hS.2.at_iff _ _).mp hs).1 hread).1,?_⟩
  intro d hd
  by_cases hdu : belongs d U
  case neg =>
    intro a u v ha hu hv
    have hx' := (h.selected hγ hS hi ((hS.2.at_iff _ _).mp hs).1 hread).1
    have hem : isEmptySet v := by
      by_contra hne
      exact hdu (hm.supports γ hγ hγκ x ((hS.1 x).mp hx') hxu d ⟨v,hv,hne⟩)
    obtain ⟨t,ht,_⟩ := hm.rules.1.entry (hγκ _ hd)
    have hsh := (hS.1 s).mp ((hS.2.at_iff _ _).mp hs).1
    obtain ⟨Y,hY,huY⟩ := hsh.1.2 d u hu
    exact ⟨t,ht,(hm.rules.2 d t ht a (ha.history hsh) Y hY u huY).2.1 v hem⟩
  obtain ⟨j,hj,hdj⟩ := h.covers d hd hdu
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
    ((hm.order hγ hγκ hS).2.2 _ _ _ hzs hs) hread hx⟩


theorem meet {D : M} (hi : belongs i I) (hV : graphAt A i V)
    (hd : ∀ a x, graphAt V a x → belongs x D) (hs : graphAt L s q) :
    ∃ x, belongs x U ∧ belongs x D ∧ groundCompatible L s x := by
  obtain ⟨z,x,hzs,⟨V',a,hV',_,hx⟩,hxU,hzx⟩ := h.realize_cut hm hγ hγκ hS hr hi hs
  obtain rfl := h.threads.single hV' hV
  exact ⟨x,hxU,hd a x hx,z,hzs,hzx⟩

end groundHullChain
end Michael.Internal
