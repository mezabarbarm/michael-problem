module

public import Michael.Model.GroundSumLocalPrefixes
public import Michael.Forcing.GroundGenericFactorHulls

/-! # Properness of every prefix of the sum iteration

The ordinal 0 is used as the initial cut. Its unique condition is
a supported master. A singleton request for the original condition
is enough since each prefix order is separative. All additional closure
requirements are internal Skolem operations on the same carrier.

This proof does not use a hypothesis of global properness or Laver
preservation.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K U P R p W e I b γ X Y : M}

theorem groundMasterSystem.layer_master (hm : groundMasterSystem T C w κ K U)
    (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hγu : belongs γ U) (he : isEmptySet e) (heu : belongs e U)
    (hP : groundLayer T C w γ P R) (hp : belongs p P)
    (hs : singletonSet W p) (hwu : belongs W U) :
    ∃ q, graphAt R q p ∧ groundMasterOn P R U q := by
  have heo : ordinalSet e := ⟨fun d hd => (he d hd).elim,fun d hd => (he d hd).elim⟩
  have heγ : isSubset e γ := fun d hd => (he d hd).elim
  have hfe : functionOn e e := ⟨e,fun d hd => (he d hd).elim,fun d hd => (he d hd).elim⟩
  obtain ⟨Q,Z,hQ⟩ := hm.layer heo (fun _ e => hγκ _ (heγ _ e))
  obtain ⟨π,hπ,_⟩ := ground_history_projection hP.1 hQ.1 heγ
  have only (a : M) (ha : belongs a Q) : a = e :=
    ((hQ.1 a).mp ha).1.1.ext hfe (fun d hd => (he d hd).elim)
  obtain ⟨a,ha,hpa,_⟩ := hπ.1.2 p hp
  have hae := only a ha
  subst a
  have ho := hm.order heo (fun _ e => hγκ _ (heγ _ e)) hQ
  have hm0 : groundMasterOn Q Z U e := by
    intro D _ hd s hse
    obtain ⟨d,hdd,hde⟩ := hd.2 e ha
    have hde' := only d (hd.1 _ hdd)
    subst d
    exact ⟨e,heu,hdd,s,ho.1 _ (ho.2.1 _ _ hse).1,hse⟩
  have hsup : groundSupported e U := by
    rintro d ⟨x,hx,_⟩
    exact (he _ (hfe.domain hx)).elim
  have hw : isSubset W P := by
    intro x hx
    obtain rfl := (hs x).mp hx
    exact hp
  have hpred : groundProjectedPredense Z π W e := by
    intro s hse
    exact ⟨p,(hs p).mpr rfl,e,hpa,s,ho.1 _ (ho.2.1 _ _ hse).1,hse⟩
  obtain ⟨q,hq,_,_,hqM,hd⟩ := hm.climb_all hγ hγκ hγu
    e heo heγ heu Q Z hQ P R hP π hπ e ha hsup hm0 W hwu hw hpred
  refine ⟨q,?_,hqM⟩
  by_contra hn
  obtain ⟨s,_,hsq,hbad⟩ := hm.separative γ hγ hγκ P R hP q p hq hp hn
  obtain ⟨x,hx,t,hts,htx⟩ := hd s hsq
  obtain rfl := (hs x).mp hx
  exact hbad t ((hP.2.at_iff _ _).mp hts).1 hts htx

theorem groundSumIteration.prefix_proper [Countable M] (h : groundSumIteration w K κ C T X Y b)
    (hs : groundIndexSystem w W K κ I C) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hP : groundLayer T C w γ P R) : groundProper P R w := by
  have hκ := hs.second.cardinal.1
  obtain ⟨D,V,A,ha⟩ := ground_history_parameters hs.alphabet hκ w
  have hkD := (ha.cut_iff hκ hγ).mpr hγκ
  obtain ⟨e,hew,he⟩ := hs.omega.1.1
  have heo := hs.omega.member_ordinal hew
  have heD := (ha.cut_iff hκ heo).mpr (fun d hd => (he d hd).elim)
  have hw := hs.omega
  have h₁ := (h.systems hs ha).and hw (groundClosedSets.constant hw (ha.cut _ hkD))
  have h₂ := h₁.and hw (groundClosedSets.constant hw (ha.cut _ heD))
  have h₃ := groundClosedSets.binary hw A (singletonSetF 2 0) (default : Fin 0 → M)
    (fun x _ z => singletonSet z x) (fun _ _ _ => realize_singletonSet _ _ _ _)
    (fun _ _ _ _ hz hz' => extensionality fun d => (hz d).trans (hz' d).symm)
  obtain ⟨F,hf,hcl⟩ := h₂.and hw h₃
  refine ⟨A,F,ha.parameters hkD hP.1 R,hf,?_⟩
  intro U hu hc ho p hp hpu
  obtain ⟨⟨⟨hm,hku⟩,heu⟩,hsi⟩ := hcl U hu hc ho
  obtain ⟨Y,hY⟩ := doubleton_exists p p
  have hy := singleton_iff.mpr hY
  have hya : belongs Y A := by
    apply ha.sets
    intro x hx
    obtain rfl := (hy x).mp hx
    exact ha.stage hkD hP.1 _ hp
  exact hm.layer_master hγ hγκ (hku p hpu) he (heu p hpu) hP hp hy (hsi p hpu p hpu Y hya hy)

end Michael.Internal

