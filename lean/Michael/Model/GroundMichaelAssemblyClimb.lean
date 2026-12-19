module

public import Michael.Model.GroundMichaelAssemblyOrbit

/-! # The internal interval extension theorem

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

namespace groundMasterSystem
variable (hm : groundMasterSystem T C w κ K U)
include hm

theorem climb_limit (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hγu : belongs γ U)
    (hl : ∀ k, ¬isSuccessor k γ)
    (ih : ∀ j, belongs j γ → belongs j U → groundClimbTo T C w U j)
    (hi : belongs i γ) (hiu : belongs i U) : groundClimb T C w U i γ := by
  intro P R hP S L hS π hπ p hp hs hmp W hwu hW hpred
  obtain ⟨V,_,ht⟩ := (hm.closed i γ (hγ.member hi) hγ hγκ hiu hγu
    (hγ.1 i hi) P R hP S L hS π hπ W hwu hW).2
  obtain ⟨a,ha⟩ := pairCode_exists p V
  obtain ⟨x,hx⟩ := pairCode_exists i a
  have htx : groundMasterTriple x i p V := ⟨a,hx,ha⟩
  have hx' : groundMasterState T C w U γ S L x :=
    ⟨i,p,V,htx,hi,hiu,hs,P,R,π,W,hP,hπ,hp,hmp,hW,hpred,ht⟩
  obtain ⟨g,f,hg,hf,h0,hstate,hmove⟩ := hm.run hγ hγκ hγu hl hS ih hx'
  obtain ⟨J,F,H,hJ,hF,hH,decode⟩ := groundMasterState.decode hg hstate
  have stage (n j q v : M) (hj : graphAt J n j) (hq : graphAt F n q) (hv : graphAt H n v) :
      belongs j γ ∧ belongs j U ∧ groundLaverLimitStage T C w U S L j q v := by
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
  have clock : groundHullClock T C w U γ S L J F H := by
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
  apply clock.finish hm hγ hγκ hS hj hq
  · intro z hz a y hzy
    obtain rfl := hH.single hv hz
    exact (ht.1.entry hzy).2
  · intro D hd hD
    obtain ⟨m,k,z,_,hz,_,he'⟩ := schedule D hd
    exact ⟨m,z,hz,he' hD⟩

theorem climb_all (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hγu : belongs γ U) :
    groundClimbTo T C w U γ := by
  obtain ⟨D,hD⟩ := ground_successor γ
  obtain ⟨X,hX⟩ := ground_separate D
    (belongsF 4 3 ⊓ notQ (groundClimbToF 0 1 2 3 4)) ![T,C,w,U]
  simp only [BoundedFormula.realize_inf,notQ,BoundedFormula.realize_not,
    realize_belongs,realize_groundClimbTo] at hX
  change ∀ j, belongs j X ↔ belongs j D ∧ belongs j U ∧ ¬ groundClimbTo T C w U j at hX
  by_contra hbad
  obtain ⟨j,hj,hmin⟩ := ground_minimal (show ∃ j, belongs j X from
    ⟨γ,(hX γ).mpr ⟨(hD γ).mpr (.inr rfl),hγu,hbad⟩⟩)
  obtain ⟨hjD,hju,hn⟩ := (hX j).mp hj
  have hdord := hD.ordinal hγ
  have hjo := hdord.member hjD
  have hjγ := (hjo.subset_iff_le hγ).mpr ((hD j).mp hjD)
  have hjκ : isSubset j κ := fun a ha => hγκ _ (hjγ _ ha)
  have ih (k : M) (hk : belongs k j) (hku : belongs k U) : groundClimbTo T C w U k := by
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
      exact hm.climb_succ hjo hjκ hik hkj hju (ih k hk hku i hi hik hiu)
    · exact hm.climb_limit hjo hjκ hju (fun k h => hs ⟨k,h⟩) ih hij' hiu
  · exact ground_climb_refl T C w U i

end groundMasterSystem
end Michael.Internal
