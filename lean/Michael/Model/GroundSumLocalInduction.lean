module

public import Michael.Model.GroundSumLocalOrbit

/-! # The internal interval extension theorem for arbitrary tags

An arbitrary limit is handled by the master clock. A least bad
target is then excluded by separation on the internal successor
of κ and Foundation. Nothing assumes that the ordinals of the model
are externally well founded.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K U γ S L i j p q V Z A D B x y X g : M}

namespace groundLocalMasterSystem
variable (hm : groundLocalMasterSystem T C w κ K U)
include hm

theorem tagged_refl (hi : ordinalSet i) (hiκ : isSubset i κ) :
    groundLocalInterval T C w U i i := by
  intro P R hP S L hS π hπ p hp hmp B hb
  obtain ⟨rfl,rfl⟩ := hP.unique hS
  have ho := hm.order hi hiκ hP
  have same : ∀ d, belongs d P → graphAt π d d := by
    intro d hd
    exact (hπ.at_iff hP.1 hd d).mpr ⟨((hP.1 d).mp hd).1.1,fun _ h => h⟩
  refine ⟨p,same p hp,hmp,?_⟩
  intro r hr
  obtain ⟨d,x,hdr,hdx⟩ := hb.2 r hr
  obtain ⟨_,hx,b,hxb,hdb⟩ := hb.1 d x hdx
  have eb := hπ.1.single hx hxb (same x hx)
  subst b
  have hd := (ho.2.1 _ _ hdr).1
  exact ⟨d,d,d,x,hdr,same d hd,ho.1 _ hd,hdx,hdb⟩

theorem tagged_succ {k : M} (hi : ordinalSet i) (hj : ordinalSet j) (hjκ : isSubset j κ)
    (hik : isSubset i k) (hkj : isSuccessor k j) (hku : belongs k U)
    (ih : groundLocalInterval T C w U i k) : groundLocalInterval T C w U i j := by
  intro P R hP S L hS τ hτ
  have hkj' := (hkj k).mpr (.inr rfl)
  have hk := hj.member hkj'
  have hkκ := hjκ _ hkj'
  have hsub := hm.ordinal.1 k hkκ
  obtain ⟨Q,Z,hQ⟩ := hm.layer hk hsub
  obtain ⟨σ,hσ,_⟩ := ground_history_projection hS.1 hQ.1 (hj.1 k hkj')
  obtain ⟨π,hπ,_⟩ := ground_history_projection hQ.1 hP.1 hik
  have had := hm.adjacent k hkκ hku j hkj Q Z hQ S L hS σ hσ
  apply (ih P R hP Q Z hQ π hπ).comp had (hm.order hi (fun _ e => hsub _ (hik _ e)) hP)
    (hm.order hk hsub hQ) (hm.restrict hi hsub hik hP hQ hπ)
    (hm.restrict hk hjκ (hj.1 k hkj') hQ hS hσ)
  · exact fun _ _ _ e f => hτ.compose_at hS.1 hσ hπ e f
  · intro x y a hxy hxa
    have hx := (show functionOn σ S from ⟨Q,hσ.1⟩).domain hxy
    exact (hπ.at_iff hQ.1 (hσ.1.value hx hxy) _).mpr
      ((hτ.2 _ _ hxa).nested (hσ.2 _ _ hxy) ((hS.1 _).mp hx).1.1 hik)
  · exact fun _ _ hxu hxy => hm.closed_at hk hsub hS hσ hku hxu hxy

theorem tagged_limit (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hγu : belongs γ U)
    (hl : ∀ k, ¬isSuccessor k γ)
    (ih : ∀ j, belongs j γ → belongs j U → groundLocalIntervalTo T C w U j)
    (hi : belongs i γ) (hiu : belongs i U) : groundLocalInterval T C w U i γ := by
  intro P R hP S L hS π hπ p hp hmp B hb
  have ho := hm.order (hγ.member hi) (fun d e => hγκ _ (hγ.1 i hi d e)) hP
  obtain ⟨W,V,_,hW,hwu,hpred,ht,htag⟩ := hb.thread ho
  obtain ⟨a,ha⟩ := pairCode_exists p V
  obtain ⟨x,hx⟩ := pairCode_exists i a
  have htx : groundMasterTriple x i p V := ⟨a,hx,ha⟩
  have hx' : groundLocalMasterState T C w U γ S L x :=
    ⟨i,p,V,htx,hi,hiu,P,R,π,W,hP,hπ,hp,hmp,hW,hpred,ht,
      fun _ _ _ e => hwu _ (ht.entry e).2⟩
  obtain ⟨g,f,hg,hf,h0,hstate,hmove⟩ := hm.run hγ hγκ hγu hl hS ih hx'
  obtain ⟨J,F,H,hJ,hF,hH,decode⟩ := groundLocalMasterState.decode hg hstate
  have stage (n j q v : M) (hj : graphAt J n j) (hq : graphAt F n q) (hv : graphAt H n v) :
      belongs j γ ∧ belongs j U ∧ groundLaverLocalStage T C w U S L j q v := by
    obtain ⟨y,hy,_⟩ := hg.entry (hJ.domain hj)
    exact (hstate n y hy).unpack (decode n y j q v hy hj hq hv)
  have move (n m j k q r v z D : M) (hnm : isSuccessor n m)
      (hj : graphAt J n j) (hk : graphAt J m k)
      (hq : graphAt F n q) (hr : graphAt F m r)
      (hv : graphAt H n v) (hz : graphAt H m z) (hD : graphAt f n D) :
      belongs j k ∧ isSubset q r ∧ (belongs D γ → belongs D k) ∧
        (groundDense S L D → ∀ a b, graphAt z a b → belongs b D) ∧
        groundMasterLink T S L j k r v z := by
    obtain ⟨b,hb,_⟩ := hg.entry (hJ.domain hj)
    obtain ⟨c,hc,_⟩ := hg.entry (hJ.domain hk)
    exact (hmove n m b c D hnm hb hc hD).unpack (decode n b j q v hb hj hq hv)
      (decode m c k r z hc hk hr hz)
  have schedule (D : M) (hd : belongs D U) :
      ∃ m k z, graphAt J m k ∧ graphAt H m z ∧ (belongs D γ → belongs D k) ∧
        (groundDense S L D → ∀ a b, graphAt z a b → belongs b D) := by
    obtain ⟨n,hn,hD⟩ := hf.2 D hd
    obtain ⟨m,hmw,hnm⟩ := hm.omega.1.2 n hn
    obtain ⟨j,hj,_⟩ := hJ.entry hn
    obtain ⟨k,hk,_⟩ := hJ.entry hmw
    obtain ⟨q,hq,_⟩ := hF.entry hn
    obtain ⟨r,hr,_⟩ := hF.entry hmw
    obtain ⟨v,hv,_⟩ := hH.entry hn
    obtain ⟨z,hz,_⟩ := hH.entry hmw
    obtain ⟨_,_,h1,h2,_⟩ := move n m j k q r v z D hnm hj hk hq hr hv hz hD
    exact ⟨m,k,z,hk,hz,h1,h2⟩
  have clock : groundLocalHullClock T C w U γ S L J F H := by
    refine ⟨hJ.bounded_by ?_,hF,hH,?_,fun n j q v hj hq hv => (stage n j q v hj hq hv).2.2,?_⟩
    · intro n j hj
      obtain ⟨q,hq,_⟩ := hF.entry (hJ.domain hj)
      obtain ⟨v,hv,_⟩ := hH.entry (hJ.domain hj)
      exact (stage n j q v hj hq hv).1
    · intro d hd hdu
      obtain ⟨m,k,_,hk,_,he,_⟩ := schedule d hdu
      exact ⟨m,k,hk,he hd⟩
    · intro n m j k q r hnm hj hk hq hr
      obtain ⟨D,_,hD,_⟩ := hf.1.2 n (hJ.domain hj)
      obtain ⟨v,hv,_⟩ := hH.entry (hJ.domain hj)
      obtain ⟨z,hz,_⟩ := hH.entry (hJ.domain hk)
      obtain ⟨h1,h2,_⟩ := move n m j k q r v z D hnm hj hk hq hr hv hz hD
      exact ⟨h1,h2,fun v z hv hz => (move n m j k q r v z D hnm hj hk hq hr hv hz hD).2.2.2.2⟩
  obtain ⟨e,hew,he⟩ := hm.omega.1.1
  obtain ⟨j,hj,_⟩ := hJ.entry hew
  obtain ⟨q,hq,_⟩ := hF.entry hew
  obtain ⟨v,hv,_⟩ := hH.entry hew
  obtain ⟨rfl,rfl,rfl⟩ := htx.unique (decode e x j q v (h0 _ he) hj hq hv)
  apply clock.finish hm.togroundMasterSystem hγ hγκ hS hj hq hP hπ
  · intro z hz a y hap hzy
    obtain rfl := hH.single hv hz
    exact htag a y hap hzy
  · intro D hd hD
    obtain ⟨m,k,z,_,hz,_,he'⟩ := schedule D hd
    exact ⟨m,z,hz,he' hD⟩

theorem tagged_all (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hγu : belongs γ U) :
    groundLocalIntervalTo T C w U γ := by
  obtain ⟨D,hD⟩ := ground_successor γ
  obtain ⟨X,hX⟩ := ground_separate D
    (belongsF 4 3 ⊓ notQ (groundLocalIntervalToF 0 1 2 3 4)) ![T,C,w,U]
  simp only [BoundedFormula.realize_inf,notQ,BoundedFormula.realize_not,
    realize_belongs,realize_groundLocalIntervalTo] at hX
  change ∀ j, belongs j X ↔ belongs j D ∧ belongs j U ∧ ¬ groundLocalIntervalTo T C w U j at hX
  by_contra hbad
  obtain ⟨j,hj,hmin⟩ := ground_minimal (show ∃ j, belongs j X from
    ⟨γ,(hX γ).mpr ⟨(hD γ).mpr (.inr rfl),hγu,hbad⟩⟩)
  obtain ⟨hjD,hju,hn⟩ := (hX j).mp hj
  have hdord := hD.ordinal hγ
  have hjo := hdord.member hjD
  have hjγ := (hjo.subset_iff_le hγ).mpr ((hD j).mp hjD)
  have hjκ : isSubset j κ := fun a ha => hγκ _ (hjγ _ ha)
  have ih (k : M) (hk : belongs k j) (hku : belongs k U) : groundLocalIntervalTo T C w U k := by
    by_contra hnot
    exact hmin k hk ((hX k).mpr ⟨hdord.1 _ hjD _ hk,hku,hnot⟩)
  apply hn
  intro i hi hij hiu
  rcases (hi.subset_iff_le hjo).mp hij with hij'|rfl
  · by_cases hs : ∃ k, isSuccessor k j
    · obtain ⟨k,hkj⟩ := hs
      have hk := (hkj k).mpr (.inr rfl)
      have hku := (hm.cuts k j (hjκ _ hk) hkj).mpr hju
      have hik := (hi.subset_iff_le (hjo.member hk)).mpr ((hkj i).mp hij')
      exact hm.tagged_succ hi hjo hjκ hik hkj hku (ih k hk hku i hi hik hiu)
    · exact hm.tagged_limit hjo hjκ hju (fun k h => hs ⟨k,h⟩) ih hij' hiu
  · exact hm.tagged_refl hi hjκ

end groundLocalMasterSystem
end Michael.Internal

