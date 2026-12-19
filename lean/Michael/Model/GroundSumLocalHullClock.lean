module

public import Michael.Model.GroundSumLocalHull

/-! # Reindexing the clock for a tagged request

Unlike the clock for capturing Laver rows, the cuts here need
not be cofinal in the ambient ordinal. The same internal induction
proves coherence. We retain the values of both reindexed maps,
including the initial prefix.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M]
variable {T C w U γ S L J P V : M}

structure groundLocalHullClock (T C w U γ S L J P V : M) : Prop where
  cuts : functionGraph J w γ
  prefixes : functionOn P w
  threads : functionOn V w
  cofinal : ∀ d, belongs d γ → belongs d U → ∃ n i, graphAt J n i ∧ belongs d i
  stage : ∀ n i p v, graphAt J n i → graphAt P n p → graphAt V n v →
    groundLaverLocalStage T C w U S L i p v
  next : ∀ n m i j p q, isSuccessor n m → graphAt J n i → graphAt J m j →
    graphAt P n p → graphAt P m q → belongs i j ∧ isSubset p q ∧
      ∀ v v', graphAt V n v → graphAt V m v' →
      ∀ I A, functionOn A I → graphAt A i v → graphAt A j v' →
        groundLaverLimitLink T S L A i j q

variable [M ⊨ ZFC.theory]
variable {I F A n m i j p q : M}

private theorem master_reindex_clock (hJ : functionOn J w)
    (hin : ∀ n m i, graphAt J n i → graphAt J m i → n = m)
    (hr : groundRange J I) (hP : functionOn P w) :
    ∃ F, functionOn F I ∧ ∀ n i p, graphAt J n i → (graphAt F i p ↔ graphAt P n p) := by
  obtain ⟨F,hf,he⟩ := ground_uniformize I (exQ (graphAtF 0 4 2 ⊓ graphAtF 1 4 3))
    ![J,P] (by
      intro i hi
      obtain ⟨n,hn⟩ := (hr i).mp hi
      obtain ⟨p,hp,_⟩ := hP.entry (hJ.domain hn)
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
      exact ⟨p,n,hn,hp⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at he
  have e : ∀ i p, graphAt F i p → ∃ n, graphAt J n i ∧ graphAt P n p := he
  refine ⟨F,hf,?_⟩
  intro n i p hi
  have read : ∀ q, graphAt F i q → graphAt P n q := by
    intro q hq
    obtain ⟨m,hm,hq'⟩ := e i q hq
    exact hin m n i hm hi ▸ hq'
  refine ⟨read p,fun hp => ?_⟩
  obtain ⟨q,hq,_⟩ := hf.entry ((hr i).mpr ⟨n,hi⟩)
  exact hP.single (read q hq) hp ▸ hq

namespace groundLocalHullClock
variable (h : groundLocalHullClock T C w U γ S L J P V)
include h

omit [M ⊨ ZFC.theory] in
theorem on : functionOn J w := ⟨γ,h.cuts⟩

/-- The bad indices form an internal set. Taking its least element
does not presume external well-foundedness of the model. -/
theorem earlier (hw : omegaSet w) (hγ : ordinalSet γ)
    (hnm : belongs n m) (hi : graphAt J n i) (hj : graphAt J m j)
    (hp : graphAt P n p) (hq : graphAt P m q) :
    belongs i j ∧ isSubset p q := by
  obtain ⟨D,hD⟩ := ground_separate w (belongsF 0 5 ⊓ exQ (exQ
    (graphAtF 1 5 6 ⊓ (graphAtF 2 5 7 ⊓ notQ (belongsF 3 6 ⊓ isSubsetF 4 7)))))
    ![n,J,P,i,p]
  simp only [BoundedFormula.realize_inf,exQ,notQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_not,realize_belongs,realize_graphAt,realize_isSubset] at hD
  change ∀ k, belongs k D ↔ belongs k w ∧ belongs n k ∧ ∃ l r,
    graphAt J k l ∧ graphAt P k r ∧ ¬ (belongs i l ∧ isSubset p r) at hD
  by_contra hbad
  obtain ⟨k,hk,hmin⟩ := ground_minimal
    (show ∃ k, belongs k D from ⟨m,(hD m).mpr ⟨h.on.domain hj,hnm,j,q,hj,hq,hbad⟩⟩)
  obtain ⟨hkw,hnk,l,r,hl,hr,hn⟩ := (hD k).mp hk
  rcases hw.zero_or_successor hkw with he|⟨t,ht,hsk⟩
  · exact he n hnk
  obtain ⟨a,ha,_⟩ := h.on.entry ht
  obtain ⟨s,hs,_⟩ := h.prefixes.entry ht
  obtain ⟨hal,hsr,_⟩ := h.next t k a l s r hsk ha hl hs hr
  apply hn
  rcases (hsk n).mp hnk with hnt|rfl
  · have prev : belongs i a ∧ isSubset p s := by
      by_contra hprev
      exact hmin t ((hsk t).mpr (.inr rfl)) ((hD t).mpr ⟨ht,hnt,a,s,ha,hs,hprev⟩)
    exact ⟨(hγ.member (h.cuts.value hkw hl)).1 _ hal _ prev.1,
      fun d hd => hsr d (prev.2 d hd)⟩
  · obtain rfl := h.on.single ha hi
    obtain rfl := h.prefixes.single hs hp
    exact ⟨hal,hsr⟩

theorem compare (hw : omegaSet w) (hγ : ordinalSet γ)
    (hi : graphAt J n i) (hj : graphAt J m j) (hij : belongs i j) :
    belongs n m := by
  rcases ground_ordinal_compare (hw.member_ordinal (h.on.domain hi))
      (hw.member_ordinal (h.on.domain hj)) with e|rfl|e
  · exact e
  · exact (ground_not_self _ (h.on.single hi hj ▸ hij)).elim
  · obtain ⟨p,hp,_⟩ := h.prefixes.entry (h.on.domain hi)
    obtain ⟨q,hq,_⟩ := h.prefixes.entry (h.on.domain hj)
    have hji := (h.earlier hw hγ e hj hi hq hp).1
    exact (ground_not_self _ ((hγ.member (h.cuts.value (h.on.domain hi) hi)).1 _ hji _ hij)).elim

theorem assemble (hw : omegaSet w) (hγ : ordinalSet γ) :
    ∃ I F A, groundLocalHullChain T C w U γ S L I F A ∧
      ∀ n i v p, graphAt J n i → graphAt V n v → graphAt P n p →
        belongs i I ∧ graphAt A i v ∧ graphAt F i p := by
  have hin : ∀ n m i, graphAt J n i → graphAt J m i → n = m := by
    intro n m i hi hj
    obtain ⟨p,hp,_⟩ := h.prefixes.entry (h.on.domain hi)
    obtain ⟨q,hq,_⟩ := h.prefixes.entry (h.on.domain hj)
    rcases ground_ordinal_compare (hw.member_ordinal (h.on.domain hi))
      (hw.member_ordinal (h.on.domain hj)) with e|e|e
    · exact (ground_not_self i (h.earlier hw hγ e hi hj hp hq).1).elim
    · exact e
    · exact (ground_not_self i (h.earlier hw hγ e hj hi hq hp).1).elim
  obtain ⟨I,hI,_⟩ := h.on.range
  obtain ⟨F,hF,ef⟩ := master_reindex_clock h.on hin hI h.prefixes
  obtain ⟨A,hA,ea⟩ := master_reindex_clock h.on hin hI h.threads
  have sub : isSubset I γ := by
    intro i hi
    obtain ⟨n,hn⟩ := (hI i).mp hi
    exact h.cuts.value (h.on.domain hn) hn
  refine ⟨I,F,A,⟨(h.on.onto hI).reverse,?_,sub,hF,hA,?_,?_,?_⟩,?_⟩
  · intro d hd hdu
    obtain ⟨n,i,hi,hdi⟩ := h.cofinal d hd hdu
    exact ⟨i,(hI i).mpr ⟨n,hi⟩,hdi⟩
  · intro i p v hp hv
    obtain ⟨n,hn⟩ := (hI i).mp (hF.domain hp)
    exact h.stage _ _ _ _ hn ((ef _ _ _ hn).mp hp) ((ea _ _ _ hn).mp hv)
  · intro i p j q hp hq hij
    obtain ⟨n,hn⟩ := (hI i).mp (hF.domain hp)
    obtain ⟨m,hm⟩ := (hI j).mp (hF.domain hq)
    exact (h.earlier hw hγ (h.compare hw hγ hn hm hij) hn hm
      ((ef _ _ _ hn).mp hp) ((ef _ _ _ hm).mp hq)).2
  · intro i j q hi hq hij
    obtain ⟨n,hn⟩ := (hI i).mp hi
    obtain ⟨m,hm⟩ := (hI j).mp (hF.domain hq)
    have hnm := h.compare hw hγ hn hm hij
    rcases hw.zero_or_successor (h.on.domain hm) with he|⟨t,ht,hsm⟩
    · exact (he n hnm).elim
    obtain ⟨k,hk,_⟩ := h.on.entry ht
    obtain ⟨r,hr,_⟩ := h.prefixes.entry ht
    obtain ⟨v,hv,_⟩ := h.threads.entry ht
    obtain ⟨v',hv',_⟩ := h.threads.entry (h.on.domain hm)
    obtain ⟨hkj,_,link⟩ := h.next t m k j r q hsm hk hm hr ((ef _ _ _ hm).mp hq)
    refine ⟨k,(hI k).mpr ⟨t,hk⟩,?_,hkj,link v v' hv hv' I A hA
      ((ea _ _ _ hk).mpr hv) ((ea _ _ _ hm).mpr hv')⟩
    rcases (hsm n).mp hnm with e|rfl
    · obtain ⟨p,hp,_⟩ := h.prefixes.entry (h.on.domain hn)
      have hik := (h.earlier hw hγ e hn hk hp hr).1
      exact fun d hd => (hγ.member (h.cuts.value ht hk)).1 _ hik _ hd
    · obtain rfl := h.on.single hn hk
      exact fun _ e => e
  · intro n i v p hi hv hp
    exact ⟨(hI i).mpr ⟨n,hi⟩,(ea n i v hi).mpr hv,(ef n i p hi).mpr hp⟩


theorem finish {κ K B Q R π : M} (hm : groundMasterSystem T C w κ K U)
    (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L)
    (hi : graphAt J n i) (hp : graphAt P n p)
    (hQ : groundLayer T C w i Q R) (hπ : groundHistoryProjection π S Q i)
    (hs : ∀ v, graphAt V n v → ∀ a x, graphAt R a p → graphAt v a x →
      ∃ c, graphAt R a c ∧ graphAt B c x)
    (hd : ∀ D, belongs D U → groundDense S L D →
      ∃ m v, graphAt V m v ∧ ∀ a y, graphAt v a y → belongs y D) :
    ∃ s, graphAt π s p ∧ groundMasterOn S L U s ∧
      ∀ r, graphAt L r s → ∃ z a b x, graphAt L z r ∧ graphAt π z a ∧
        graphAt R a b ∧ graphAt B b x ∧ graphAt L z x := by
  obtain ⟨I,F,A,hc,hf⟩ := h.assemble hm.omega hγ
  obtain ⟨s,hss,hr⟩ := hc.concatenate hm hγ hγκ hS
  obtain ⟨v,hv,_⟩ := h.threads.entry (h.on.domain hi)
  obtain ⟨hi',hv',hp'⟩ := hf _ _ _ _ hi hv hp
  have hsp := (hπ.at_iff hS.1 hss _).mpr (hr i p hp')
  refine ⟨s,hsp,?_,?_⟩
  · intro D hdu hD r hrs
    obtain ⟨m,z,hz,he⟩ := hd D hdu hD
    obtain ⟨j,hj,_⟩ := h.on.entry (h.threads.domain hz)
    obtain ⟨t,ht,_⟩ := h.prefixes.entry (h.threads.domain hz)
    obtain ⟨hj',hz',_⟩ := hf _ _ _ _ hj hz ht
    exact hc.meet hm hγ hγκ hS hr hj' hz' he hrs
  · intro r hrs
    obtain ⟨z,x,hzr,⟨v',a,hv'',ha,hx⟩,_,hzx⟩ :=
      hc.realize_cut hm hγ hγκ hS hr hi' hrs
    obtain rfl := hc.threads.single hv' hv''
    have ho := hm.order hγ hγκ hS
    have hza := (hπ.at_iff hS.1 (ho.2.1 _ _ hzr).1 _).mpr ha
    have hiγ := hc.cuts _ hi'
    have hpr := hm.restrict (hγ.member hiγ) hγκ (hγ.1 i hiγ) hQ hS hπ
    obtain ⟨b,hab,hbx⟩ := hs v hv a x (hpr.mono hza hsp (ho.2.2 _ _ _ hzr hrs)) hx
    exact ⟨z,a,b,x,hzr,hza,hab,hbx,hzx⟩

end groundLocalHullClock
end Michael.Internal

