module

public import Michael.Model.GroundSumAdvance
public import Michael.Forcing.GroundRegularSeparation

/-! # Separativity of every stage of the internal sum iteration -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R S L T C κ K w W I i j H Z t B α a x y Y : M}

def groundLocalSeparation (T i C w : M) : Prop :=
  ∀ a, groundHistory a i C w → ∀ Y, graphAt C i Y → ∀ x y, belongs x Y → belongs y Y →
    ¬groundComparison T i a x y →
      ∃ q z, groundHistory q i C w ∧ groundHistoryLE T i q a ∧ belongs z Y ∧
        groundComparison T i q z x ∧ ∀ r, groundHistory r i C w → groundHistoryLE T i r q →
          ∀ u, belongs u Y → groundComparison T i r u z → ¬groundComparison T i r u y

theorem groundSumIteration.local_separation [Countable M] (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hi : belongs i κ) : groundLocalSeparation T i C w := by
  obtain ⟨P,R,b,F,hf⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hi
  obtain ⟨U,Q,V,m,Y,e,g,_,hg,hY,hstep,hst⟩ := h.stage hi hf
  intro a ha Y' hY' x y hx hy hn
  obtain rfl := hs.alphabet.1.single hY hY'
  have haP := (hf.histories a).mpr ha
  obtain ⟨q,z,hq,hz,hzx,he⟩ := hst.separates hf.order
    (fun _ hg => (hg.sum_step hf.order hst.1 hstep).2.2.1) haP hx hy
    (fun e => hn ⟨_,hg,e⟩)
  obtain ⟨hqP,_,hqa⟩ := (hf.relation.at_iff _ _).mp hq
  refine ⟨q,z,(hf.histories q).mp hqP,hqa,hz,⟨_,hg,hzx⟩,?_⟩
  intro r hr hrq u hu huz huy
  exact he r ((hf.relation.at_iff _ _).mpr ⟨(hf.histories _).mpr hr,hqP,hrq⟩)
    u hu ((groundComparison.at_iff h.1.1 hg).mp huz) ((groundComparison.at_iff h.1.1 hg).mp huy)

theorem groundRules.separative (ht : groundRules T κ C w)
    (hw : omegaSet w) (hC : groundAlphabet κ K C) (hκ : ordinalSet κ)
    (hα : isSubset α κ) (hα' : transitiveSet α)
    (hP : groundHistories P α C w) (hR : groundHistoryOrder R P T α)
    (hsep : ∀ i, belongs i κ → groundLocalSeparation T i C w) : separativeOn P R := by
  intro p d hp hd hn
  have hp' := (hP _).mp hp
  have hd' := (hP _).mp hd
  have hbad : ¬groundHistoryLE T α p d := fun e => hn ((hR.at_iff _ _).mpr ⟨hp,hd,e⟩)
  simp only [groundHistoryLE,not_forall] at hbad
  obtain ⟨i,hi,a,x,y,ha,hx,hy,hxy⟩ := hbad
  have hiκ := hα _ hi
  have hti := (hκ.member hiκ).1
  obtain ⟨Y,hY,hxY⟩ := hp'.1.2 _ _ hx
  obtain ⟨q,z,hq,hqa,hz,hzx,hno⟩ := hsep _ hiκ a (ha.history hp') Y hY x y hxY
    (hd'.1.letter hC.1 hY hy) hxy
  obtain ⟨j,hj⟩ := ground_successor i
  have hij := (hj i).mpr (.inr rfl)
  have hjα : isSubset j α := by
    intro k hk
    rcases (hj k).mp hk with hk|rfl
    · exact hα' _ hi _ hk
    · exact hi
  obtain ⟨S,L,b,hS,hL,_,_⟩ := ht.order hC (show isSubset j κ from fun _ h =>
    hα _ (hjα _ h)) (hj.ordinal (hκ.member hiκ)).1
  obtain ⟨π,hπ,_⟩ := ground_history_projection hP hS hjα
  have proj := hπ.projection hw hC ht hα hjα (hj.ordinal (hκ.member hiκ)).1 hP hS hR hL
  obtain ⟨u,hu,hpu,_⟩ := hπ.1.2 _ hp
  have hu' := (hS u).mp hu
  have hru := hπ.2 _ _ hpu
  obtain ⟨a',ha',_⟩ := hu'.1.1.restrict (show isSubset i j from fun _ h => (hj _).mpr (.inl h))
  obtain rfl := ha.unique hp'.1.1 (ha'.trans hru)
  obtain ⟨v,⟨hv,hqv,hvz⟩,_⟩ := hq.append hw hj hY hz
  obtain ⟨g,hg,_⟩ := ht.1.entry hiκ
  have hvu : graphAt L v u := by
    refine (hL.at_iff _ _).mpr ⟨(hS _).mpr hv,hu,?_⟩
    apply (groundHistoryLE.successor_iff hti hj ht.1 hg hv hu' hqv ha' hvz
      ((hru.at_iff hp'.1.1 hij x).mpr hx)).mpr
    exact ⟨hqa,(groundComparison.at_iff ht.1 hg).mp hzx⟩
  obtain ⟨r,hrp,hrv⟩ := proj.lift hpu hvu
  refine ⟨r,(show functionOn π P from ⟨S,hπ.1⟩).domain hrv,
    hrp,?_⟩
  intro l hl hlr hld
  have hl' := (hP _).mp hl
  obtain ⟨k,hk,_⟩ := hl'.1.1.restrict (hα' _ hi)
  obtain ⟨c,hc,_⟩ := hl'.1.1.entry hi
  have hle := ((hR.at_iff _ _).mp hlr).2.2
  have hv' := hπ.2 _ _ hrv
  exact hno k (hk.history hl') (hle.restrict (hα' _ hi) hk (hqv.trans hv'))
    c (hl'.1.letter hC.1 hY hc) (hle i hi k c z hk hc (hvz.mono hv'.2))
    (((hR.at_iff _ _).mp hld).2.2 i hi k c y hk hc hy)

theorem groundSumIteration.separative [Countable M] (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hα : isSubset α κ) (hα' : transitiveSet α)
    (hP : groundHistories P α C w) (hR : groundHistoryOrder R P T α) : separativeOn P R :=
  h.1.separative hs.omega hs.alphabet hs.second.cardinal.1 hα hα' hP hR
    (fun _ hi => h.local_separation hs hi)

end Michael.Internal
