module

public import Michael.Model.GroundSumPrefixClock
public import Michael.Model.GroundMichaelAssemblyProper
public import Michael.Forcing.GroundRelativeLaverPredensityCompose

/-!
# The absolute Laver problem reduced to two interval statements

A countable unbounded set in a limit yields an internal strictly
increasing cofinal clock. Its zeroth cut lies strictly above zero.
The first bad stage reduction and the master supply are theorems
for the internal sum iteration; neither is assumed here.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w γ S L D V A K κ I W H Z t : M}

theorem ground_countable_limit_clock (hw : omegaSet w) (hγ : ordinalSet γ)
    (hwγ : isSubset w γ) (hl : ∀ i, ¬isSuccessor i γ)
    (hc : ∃ A, isSubset A γ ∧ embeds A w ∧ ∀ b, belongs b γ → ¬isSubset A b) :
    ∃ J, functionGraph J w γ ∧ (∀ e j, isEmptySet e → graphAt J e j → belongs e j) ∧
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
    (belongsF 1 2 ⊓ allQ (impQ (graphAtF 0 3 1) (belongsF 3 2))) ![F]
  simp only [BoundedFormula.realize_inf,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_graphAt,realize_belongs] at hN
  change ∀ n i, graphAt N n i ↔ belongs n w ∧ belongs i γ ∧ belongs n i ∧
    ∀ a, graphAt F a n → belongs a i at hN
  obtain ⟨E,hE⟩ := groundLocalRequest.relation γ γ (belongsF 0 1) (default : Fin 0 → M)
  simp only [realize_belongs] at hE
  change ∀ i j, graphAt E i j ↔ belongs i γ ∧ belongs j γ ∧ belongs i j at hE
  have go (n i : M) (hn : belongs n w) (hi : belongs i γ) :
      ∃ j, belongs j γ ∧ graphAt E i j ∧ graphAt N n j := by
    obtain ⟨z,hz,hiz,hnz⟩ := above i n hi (hwγ n hn)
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
      obtain ⟨j,hj,_,hnj⟩ := go e e hew (hwγ e hew)
      exact ⟨e,j,he,hj,hnj⟩
    · intro n hn i hi _ m hnm
      obtain ⟨r,hr,hnr⟩ := hw.1.2 n hn
      obtain rfl := hnr.unique hnm
      exact go r i hr hi
  obtain ⟨J,hJ,hvalid,hstep⟩ := serial.run hw
  refine ⟨J,hJ,fun e j _ hj => ((hN e j).mp (hvalid e j hj)).2.2.1,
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

theorem groundSumIteration.laver_of_shorter_intervals [Countable M]
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C)
    (hblocks : ∀ γ, belongs γ κ → isSubset w γ → (∀ i, ¬isSuccessor i γ) →
      (∃ A, isSubset A γ ∧ embeds A w ∧ ∀ b, belongs b γ → ¬isSubset A b) →
      (∀ i, belongs i γ → ∀ P R, groundLayer T C w i P R → groundLaver P R w) →
      groundPrefixIntervals T C w γ ∧
        ∃ D V A, groundHistoryParameters κ C w D V A ∧
          groundClosedSets w A (groundPrefixAdvances T C w γ)) :
    groundLaver H Z w := by
  by_contra hn
  have hm := (h.proper hs).masters hs.omega
  obtain ⟨γ,S,L,hγκ,hwγ,hl,hc,hS,hbad,ih⟩ := h.first_laver_failure_countable hs hm hn
  obtain ⟨J,hj,hpos,hinc,hco⟩ :=
    ground_countable_limit_clock hs.omega (hs.second.cardinal.1.member hγκ) hwγ hl hc
  obtain ⟨hbound,D,V,A,ha,hadv⟩ := hblocks γ hγκ hwγ hl hc ih
  exact hbad (h.laver_at_clock hs hγκ hwγ hS hj hpos hinc hco ha hadv hbound ih)

end Michael.Internal

