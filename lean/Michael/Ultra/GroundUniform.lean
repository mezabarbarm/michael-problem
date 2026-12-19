module

public import Michael.Ultra.GroundDemands

/-!
# Initial solutions and restriction of simultaneous solutions

The initial row consists of the actual restrictions of the requests.
When restricting a simultaneous solution, discarded requests are
handled by intervals already contained in the designated prefix.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω w t x f b q q' g m e A D R R' N N' l l' G G' r : M}

theorem groundUltraEntries.row (hΩ : groundUltraEntries w Ω) (he : belongs e Ω)
    (hp : pairCode e m D) : groundUltraRow w m D := by
  obtain ⟨_,_,hp',hr⟩ := (hΩ e).mp he
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  exact hr

theorem groundWindow.targets (h : groundWindow w x f q N) (hx : functionGraph x w w) :
    ∃ j, belongs j w ∧ ∀ l, belongs j l → ∀ g, functionGraph g w w →
      groundUltraAbove x g → groundWindow l g f q N := by
  obtain ⟨i,j,hni,hij,hj,hu⟩ := h
  refine ⟨j,hj,fun l hjl g hg hle => ⟨i,j,hni,hij,hjl,?_⟩⟩
  intro k a c hik hkj hka hkc
  obtain ⟨d,_,hkd,_⟩ := hx.2 k ((show functionOn g w from ⟨w,hg⟩).domain hka)
  exact fun z hz => hu k d c hik hkj hkd hkc z (hle k a d hka hkd z hz)

theorem groundDesignated.window (h : groundDesignated t g l) (hw : omegaSet w)
    (ht : functionGraph t m w) (hm : belongs m w) (hl : belongs l m)
    (hu : groundWindow l g f q N) : groundWindow m t f q N := by
  obtain ⟨i,j,hni,hij,hjl,hwin⟩ := hu
  have hj := (hw.member_ordinal hm).1 l hl j hjl
  refine ⟨i,j,hni,hij,hj,fun k a c hik hkj hka hkc => ?_⟩
  have hk := hw.transitive m hm k ((show functionOn t m from ⟨w,ht⟩).domain hka)
  have hkl := (hw.member_ordinal hk).subset_mem (hw.member_ordinal (hw.transitive m hm j hj))
    (hw.member_ordinal (hw.transitive m hm l hl)) hkj hjl
  exact hwin k a c hik hkj (h.2 k a hkl hka) hkc

theorem groundUltraAccept.weaken (h : groundUltraAccept w r q N e) (hw : omegaSet w)
    (hΩ : groundUltraEntries w Ω) (he : belongs e Ω)
    (hq : groundMonPlus w q) (hq' : groundMonPlus w q') (hle : groundUltraAbove q q')
    (hn : isSubset N' N) : groundUltraAccept w r q' N' e := by
  intro S f hp
  refine ⟨(h S f hp).1,fun hf m D hpair t ht hst => ?_⟩
  have hd := hΩ.row he hpair
  apply ((h S f hp).2 hf m D hpair t ht hst).mono hw hd.1
    (hd.2.2.2.2 t ht).1 hf.1 hq'.1 hq hle hn
  intro k hk _ a c hka hkc
  obtain rfl := hf.1.single hk hka hkc
  exact fun _ => id

theorem groundUltraUniform.initial (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (ha : isEmptySet A) (b : M) : groundUltraUniform Ω w A b := by
  intro R N l q G hd
  obtain ⟨_,hra,hN,hl,_,⟨p,hp,hGp⟩,hne,hG⟩ := hd
  obtain ⟨a,ha',hNa,hla⟩ := hw.bound_step hN hl
  obtain ⟨m,hm,ham⟩ := hw.1.2 a ha'
  have hNm := (ham N).mpr (((hw.member_ordinal hN).subset_iff_le (hw.member_ordinal ha')).mp hNa)
  obtain ⟨D,u,hu,he⟩ := ground_function G (groundRestrictionF 2 1 0) ![m] (by
    intro g hg
    simp only [realize_groundRestriction]
    exact (show functionOn g w from ⟨w,(hG g hg).1⟩).restrict (hw.transitive m hm))
  simp only [realize_groundRestriction] at he
  have desc (t : M) (ht : belongs t D) : ∃ g, belongs g G ∧ groundRestriction t g m := by
    obtain ⟨g,hg,hgt⟩ := hu.2 t ht
    exact ⟨g,hg,(he g hg t).mp hgt⟩
  have designated (g : M) (hg : belongs g G) (t : M) (h : graphAt u g t) :
      groundDesignated t g l := by
    have hr : groundRestriction t g m := (he g hg t).mp h
    refine ⟨?_,fun _ _ _ hx => hx.mono hr.2⟩
    intro k a c hka hkc
    obtain rfl := (show functionOn g w from ⟨w,(hG g hg).1⟩).single hka (hkc.mono hr.2)
    exact fun _ => id
  have hrow : groundUltraRow w m D := by
    refine ⟨hm,fun h => h N hNm,⟨p,hp,hu.reverse.trans hGp⟩,?_,?_⟩
    · intro hd
      apply hne
      intro g hg
      obtain ⟨t,ht,_⟩ := hu.1.2 g hg
      exact hd t ht
    · intro t ht
      obtain ⟨g,hg,hr⟩ := desc t ht
      have hf := hG g hg
      refine ⟨hr.1.bounded_by (fun i a hia =>
        hf.1.value (hw.transitive m hm i (hr.1.domain hia)) (hia.mono hr.2)),?_⟩
      exact fun i j a c hij hia hjc => hf.2.1 i j a c hij (hia.mono hr.2) (hjc.mono hr.2)
  obtain ⟨e,he⟩ := pairCode_exists m D
  refine ⟨e,(hΩ e).mpr ⟨m,D,he,hrow⟩,m,D,he,hNm,(ham l).mpr (.inl hla),
    fun r hr => (ha r (hra r hr)).elim,?_,?_⟩
  · intro g hg
    obtain ⟨t,ht,hgt,_⟩ := hu.1.2 g hg
    exact ⟨t,ht,designated g hg t hgt⟩
  · intro t ht
    obtain ⟨g,hg,hgt⟩ := hu.2 t ht
    exact .inr ⟨g,hg,designated g hg t hgt⟩

theorem groundUltraSolved.restrict (h : groundUltraSolved Ω w b R N l q G e)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hb : functionGraph b w w)
    (hq : groundMonPlus w q) (hq' : groundMonPlus w q')
    (hNw : belongs N' w) (hlw : belongs l' w)
    (hR : isSubset R' R) (hN : isSubset N' N) (hl : isSubset l' l)
    (hqq : groundUltraAbove q q') (hG : isSubset G' G) (hbf : groundLeFrom b f N w)
    (hwin : ∀ g, belongs g G → ¬ belongs g G' → groundWindow l g f q' N') :
    groundUltraSolved Ω w f R' N' l' q' G' e ∧
    ∀ m D, pairCode e m D → ∀ t, belongs t D → ¬groundWindow m t f q' N' →
      ∃ g, belongs g G' ∧ groundDesignated t g l := by
  obtain ⟨he,m,D,hpair,hNm,hlm,hr,hd,hex⟩ := h
  have hrow := hΩ.row he hpair
  have hN' := (hw.member_ordinal hNw).subset_mem
    (hw.member_ordinal (hw.transitive m hrow.1 N hNm)) (hw.member_ordinal hrow.1) hN hNm
  have hbad (t : M) (ht : belongs t D) (hn : ¬groundWindow m t f q' N') :
      ∃ g, belongs g G' ∧ groundDesignated t g l := by
    have ht' := (hrow.2.2.2.2 t ht).1
    rcases hex t ht with h|⟨g,hg,h⟩
    · exact (hn (h.mono hw hrow.1 ht' hb hq'.1 hq hqq hN hbf)).elim
    · by_cases hg' : belongs g G'
      · exact ⟨g,hg',h⟩
      · exact (hn (h.window hw ht' hrow.1 hlm (hwin g hg hg'))).elim
  have down {t g : M} (h : groundDesignated t g l) : groundDesignated t g l' :=
    ⟨h.1,fun k a hk => h.2 k a (hl k hk)⟩
  refine ⟨⟨he,m,D,hpair,hN',?_,fun r h => (hr r (hR r h)).weaken hw hΩ he hq hq' hqq hN,
    ?_,?_⟩,?_⟩
  · exact (hw.member_ordinal hlw).subset_mem (hw.member_ordinal (hw.transitive m hrow.1 l hlm))
      (hw.member_ordinal hrow.1) hl hlm
  · intro g hg
    obtain ⟨t,ht,h⟩ := hd g (hG g hg)
    exact ⟨t,ht,down h⟩
  · intro t ht
    by_cases hn : groundWindow m t f q' N'
    · exact .inl hn
    obtain ⟨g,hg,h⟩ := hbad t ht hn
    exact .inr ⟨g,hg,down h⟩
  · intro m' D' hp
    obtain ⟨rfl,rfl⟩ := hpair.inj hp
    exact hbad

end Michael.Internal
