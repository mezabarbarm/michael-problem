module

public import Michael.Model.GroundTailFactorIntervals
public import Michael.Model.GroundFirstEndpoint

/-!
# Lifting a cofinal clock and all of its actual quotient charts

Every cut is strictly above the base. The clock itself comes from
the original model; the orders and projections indexed by its checked
copy are assembled inside the extension.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w γ S L D V A K κ I W H Z t : M}

theorem ground_countable_limit_clock_above {β : M} (hw : omegaSet w) (hγ : ordinalSet γ)
    (hβ : belongs β γ) (hl : ∀ i, ¬isSuccessor i γ)
    (hc : ∃ A, isSubset A γ ∧ embeds A w ∧ ∀ b, belongs b γ → ¬isSubset A b) :
    ∃ J, functionGraph J w γ ∧ (∀ n j, graphAt J n j → belongs β j) ∧
      (∀ n m i j, isSuccessor n m → graphAt J n i → graphAt J m j → belongs i j) ∧
      ∀ k, belongs k γ → ∃ n i, graphAt J n i ∧ belongs k i := by
  obtain ⟨A,hA,⟨F,hF,hinj⟩,hu⟩ := hc
  have hF' : functionOn F A := ⟨w,hF⟩
  have next (i : M) (hi : belongs i γ) : ∃ j, belongs j γ ∧ belongs i j := by
    obtain ⟨j,hj⟩ := ground_successor i
    refine ⟨j,?_,(hj i).mpr (.inr rfl)⟩
    rcases ground_ordinal_compare (hj.ordinal (hγ.member hi)) hγ with e|e|e
    · exact e
    · exact (hl i (e ▸ hj)).elim
    · rcases (hj γ).mp e with h|h
      · exact (ground_not_self γ (hγ.1 i hi γ h)).elim
      · exact (ground_not_self γ (h.symm ▸ hi)).elim
  have above (x y : M) (hx : belongs x γ) (hy : belongs y γ) :
      ∃ z, belongs z γ ∧ belongs x z ∧ belongs y z := by
    rcases ground_ordinal_compare (hγ.member hx) (hγ.member hy) with h|rfl|h
    · obtain ⟨z,hz,hyz⟩ := next _ hy
      exact ⟨z,hz,(hγ.member hz).1 _ hyz _ h,hyz⟩
    · obtain ⟨z,hz,hxz⟩ := next _ hx
      exact ⟨z,hz,hxz,hxz⟩
    · obtain ⟨z,hz,hxz⟩ := next _ hx
      exact ⟨z,hz,hxz,(hγ.member hz).1 _ hxz _ h⟩
  obtain ⟨N,hN⟩ := groundLocalRequest.relation w γ
    (belongsF 1 3 ⊓ allQ (impQ (graphAtF 0 4 2) (belongsF 4 3))) ![F,β]
  simp only [BoundedFormula.realize_inf,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_graphAt,realize_belongs] at hN
  change ∀ n i, graphAt N n i ↔ belongs n w ∧ belongs i γ ∧ belongs β i ∧
    ∀ a, graphAt F a n → belongs a i at hN
  obtain ⟨E,hE⟩ := groundLocalRequest.relation γ γ (belongsF 0 1) (default : Fin 0 → M)
  simp only [realize_belongs] at hE
  change ∀ i j, graphAt E i j ↔ belongs i γ ∧ belongs j γ ∧ belongs i j at hE
  have go (n i : M) (hn : belongs n w) (hi : belongs i γ) :
      ∃ j, belongs j γ ∧ graphAt E i j ∧ graphAt N n j := by
    obtain ⟨z,hz,hiz,hnz⟩ := above i β hi hβ
    by_cases h : ∃ a, graphAt F a n
    · obtain ⟨a,ha⟩ := h
      obtain ⟨j,hj,hzj,haj⟩ := above z a hz (hA _ (hF'.domain ha))
      have hsub := (hγ.member hj).1 _ hzj
      refine ⟨j,hj,(hE i j).mpr ⟨hi,hj,hsub _ hiz⟩,(hN n j).mpr ⟨hn,hj,hsub _ hnz,?_⟩⟩
      intro a' ha'
      exact (hinj a a' n ⟨ha,ha'⟩) ▸ haj
    · exact ⟨z,hz,(hE i z).mpr ⟨hi,hz,hiz⟩,
        (hN n z).mpr ⟨hn,hz,hnz,fun a ha => (h ⟨a,ha⟩).elim⟩⟩
  have serial : groundSerialClock w γ N E := by
    constructor
    · obtain ⟨e,hew,he⟩ := hw.1.1
      obtain ⟨j,hj,_,hnj⟩ := go e β hew hβ
      exact ⟨e,j,he,hj,hnj⟩
    · intro n hn i hi _ m hnm
      obtain ⟨r,hr,hnr⟩ := hw.1.2 n hn
      obtain rfl := hnr.unique hnm
      exact go r i hr hi
  obtain ⟨J,hJ,hvalid,hstep⟩ := serial.run hw
  refine ⟨J,hJ,fun e j hj => ((hN e j).mp (hvalid e j hj)).2.2.1,
    fun n m i j hs hi hj => ((hE i j).mp (hstep n m i j hs hi hj)).2.2,?_⟩
  intro k hk
  have bad := hu k hk
  unfold isSubset at bad
  push Not at bad
  obtain ⟨a,ha,hak⟩ := bad
  obtain ⟨n,hn,han,_⟩ := hF.2 a ha
  obtain ⟨i,hi,hni,_⟩ := hJ.2 n hn
  have hai := ((hN n i).mp (hvalid n i hni)).2.2.2 a han
  refine ⟨n,i,hni,?_⟩
  rcases ground_ordinal_compare (hγ.member hk) (hγ.member (hA a ha)) with h|rfl|h
  · exact (hγ.member hi).1 a hai k h
  · exact hai
  · exact (hak h).elim


variable {P R b X Y β σ : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q B : hg.Extension ho.preorder}
theorem groundTailOrderBook.hist
    {J A D E : hg.Extension ho.preorder} (book : groundTailOrderBook hg ho T C w γ J A D)
    (h : GroundTailCharts (hg.embed ho w) (hg.embed ho γ) (hg.embed ho β) Q B J A D E) :
    ∀ n j Q', graphAt J n j → graphAt A n Q' → ∀ x, belongs x Q' → functionOn x j := by
  let _ := hg.zfc ho
  intro n j Q' hj hQ'
  obtain ⟨Z',hZ',_⟩ := h.orders.entry (h.carriers.domain hQ')
  obtain ⟨a,S',L',π,rfl,ha,_,f⟩ := book n j Q' Z' hj hQ' hZ'
  exact f.active_functions ha

variable [hg.Extension ho.preorder ⊨ ZFC.theory] [Countable M]

theorem groundSumIteration.tail_clocks
    (h : groundSumIteration w K κ C T X Y t) (hs : groundIndexSystem w W K κ I C)
    (hγl : groundLayer T C w γ P R) (hβ : ordinalSet β)
    (hγβ : belongs γ β) (hβκ : isSubset β κ)
    (hl : groundLayer T C w β S L) (hσ : groundHistoryProjection σ S P γ)
    (k : GroundFactor hg ho σ S L Q B) (hlim : groundJointLimit w β)
    (prev : groundAllIntervals T C w β) :
    ∃ J A D E, GroundTailCharts (hg.embed ho w) (hg.embed ho γ) (hg.embed ho β) Q B J A D E ∧
      groundTailOrderBook hg ho T C w γ J A D ∧ GroundTailIntervals (hg.embed ho w) J A D := by
  have hγ := hβ.member hγβ
  have hγsub := hβ.1 γ hγβ
  have hm := h.layer_master_supply hs ((h.proper hs).masters hs.omega)
    (fun i hi => hβκ _ (hγsub i hi)) hγ hγl
  obtain ⟨J,hJ,hbase,hstep,hcof⟩ := ground_countable_limit_clock_above hs.omega hβ hγβ
    hlim.2.1 hlim.2.2
  have j' := hg.embed_function ho hJ
  have base (n i) (hi : graphAt (hg.embed ho J) n i) : isSubset (hg.embed ho γ) i := by
    obtain ⟨n,i,hni,rfl,rfl⟩ := (hg.graph_embed_iff ho _ _ _).mp hi
    have ji : functionOn J w := ⟨β,hJ⟩
    exact (hg.embed_subset ho _ _).mpr ((hβ.member (hJ.value (ji.domain hni) hni)).1 _ (hbase n i hni))
  have cofinal (d) (hd : belongs d (hg.embed ho β)) :
      ∃ n i, graphAt (hg.embed ho J) n i ∧ belongs d i := by
    obtain ⟨d,hd₀,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp hd
    obtain ⟨n,i,hi,hd'⟩ := hcof d hd₀
    exact ⟨_,_,(hg.embed_graph ho _ _ _).mpr hi,(hg.embed_mem ho _ _).mpr hd'⟩
  have step (n m i j) (hnm : isSuccessor n m)
      (hi : graphAt (hg.embed ho J) n i) (hj : graphAt (hg.embed ho J) m j) : belongs i j := by
    obtain ⟨n,i,hni,rfl,rfl⟩ := (hg.graph_embed_iff ho _ _ _).mp hi
    obtain ⟨m,j,hmj,rfl,rfl⟩ := (hg.graph_embed_iff ho _ _ _).mp hj
    obtain ⟨m',hm'⟩ := ground_successor n
    obtain rfl := hg.embed_injective ho (hnm.unique (hg.embed_successor ho hm'))
    exact (hg.embed_mem ho _ _).mpr (hstep _ _ _ _ hm' hni hmj)
  obtain ⟨A,D,E,hc,book⟩ := h.tail_charts hs hγl hγ hβ hγsub hβκ hl hσ k hm j' base cofinal step
  exact ⟨_,A,D,E,hc,book,book.intervals hc hs h.1 hγl hβ hγβ hβκ prev⟩

end Michael.Internal
