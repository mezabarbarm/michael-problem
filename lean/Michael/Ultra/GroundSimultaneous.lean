module

public import Michael.Ultra.GroundUniform

/-!
# Simultaneous internal demands with separated failures

Only two demands are needed for a single-valued selector or a binary
partition. The common prefix is taken past the endpoints in both
crossing certificates.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω w A b f f' R R' N N' l l' q q' G G' x x' : M}

private theorem above_two (hw : omegaSet w) {i j : M} (hi : belongs i w) (hj : belongs j w) :
    ∃ k, belongs k w ∧ belongs i k ∧ belongs j k := by
  obtain ⟨k,hk,hik,hjk⟩ := hw.bound_step hi hj
  obtain ⟨m,hm,hs⟩ := hw.1.2 k hk
  exact ⟨m,hm,(hs i).mpr (((hw.member_ordinal hi).subset_iff_le (hw.member_ordinal hk)).mp hik),
    (hs j).mpr (.inl hjk)⟩

private theorem above_four (hw : omegaSet w) {i j a c : M}
    (hi : belongs i w) (hj : belongs j w) (ha : belongs a w) (hc : belongs c w) :
    ∃ k, belongs k w ∧ isSubset i k ∧ isSubset j k ∧ belongs a k ∧ belongs c k := by
  obtain ⟨m,hm,him,hjm⟩ := above_two hw hi hj
  obtain ⟨n,hn,han,hcn⟩ := above_two hw ha hc
  obtain ⟨k,hk,hmk,hnk⟩ := above_two hw hm hn
  have hu := (hw.member_ordinal hk).1 m hmk
  have hv := (hw.member_ordinal hk).1 n hnk
  exact ⟨k,hk,(hw.member_ordinal hk).1 i (hu i him),(hw.member_ordinal hk).1 j (hu j hjm),
    hv a han,hv c hcn⟩

theorem groundUltraUniform.mono (h : groundUltraUniform Ω w A b)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hb : functionGraph b w w)
    (hbf : groundEventuallyLE b f w) : groundUltraUniform Ω w A f := by
  intro R N l q G hd
  obtain ⟨K,hK,hbf⟩ := hbf
  obtain ⟨T,hT,hKT,hNT⟩ := hw.bound_step hK hd.2.2.1
  obtain ⟨e,he⟩ := h R T l q G ⟨hd.1,hd.2.1,hT,hd.2.2.2⟩
  have hq := hd.2.2.2.2.1
  have hqq : groundUltraAbove q q := by
    intro i a c hia hic
    obtain rfl := (show functionOn q w from ⟨w,hq.1⟩).single hia hic
    exact fun _ => id
  exact ⟨e,(he.restrict hw hΩ hb hq hq hd.2.2.1 hd.2.2.2.1
    (fun _ => id) ((hw.member_ordinal hT).1 N hNT) (fun _ => id) hqq
    (fun _ => id) (hbf.restrict hKT) (fun _ hg hn => (hn hg).elim)).1⟩

theorem groundUltraUniform.simultaneous (h : groundUltraUniform Ω w A b)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hb : functionGraph b w w)
    (hd : groundUltraDemand w A R N l q G) (hd' : groundUltraDemand w A R' N' l' q' G')
    (hc : groundCrossChoice w b f q N x) (hc' : groundCrossChoice w b f' q' N' x')
    (hx : ∀ g, belongs g G → groundUltraAbove x g)
    (hx' : ∀ g, belongs g G' → groundUltraAbove x' g)
    (hwin : groundWindow w x' f q N) (hwin' : groundWindow w x f' q' N') :
    ∃ e, groundUltraSolved Ω w f R N l q G e ∧ groundUltraSolved Ω w f' R' N' l' q' G' e ∧
      ∀ m D, pairCode e m D → ∀ t, belongs t D →
        ¬groundWindow m t f q N → groundWindow m t f' q' N' := by
  obtain ⟨_,⟨a,ha,hbf⟩,_,_,hxx⟩ := hc
  obtain ⟨_,⟨a',ha',hbf'⟩,_,_,hxx'⟩ := hc'
  obtain ⟨hR,hRA,hN,hl,hq,hG,hne,hg⟩ := hd
  obtain ⟨hR',hRA',hN',hl',hq',hG',_,hg'⟩ := hd'
  obtain ⟨j,hj,hu⟩ := hwin.targets hxx'
  obtain ⟨j',hj',hu'⟩ := hwin'.targets hxx
  obtain ⟨L,hL,hlL,hlL',hjL,hjL'⟩ := above_four hw hl hl' hj hj'
  obtain ⟨K,hK,haK,haK',hNK,hNK'⟩ := above_four hw ha ha' hN hN'
  obtain ⟨B,hB⟩ := ground_union₂ R R'
  obtain ⟨H,hH⟩ := ground_union₂ G G'
  obtain ⟨u,hU,hqu,hqu'⟩ := ground_pair_envelope hw hq.1 hq'.1
  have hD : groundUltraDemand w A B K L u H := by
    refine ⟨hR.union hw hR' (fun _ => (hB _).mp),
      fun r hr => ((hB r).mp hr).elim (hRA r) (hRA' r),hK,hL,hU,
      hG.union hw hG' (fun _ => (hH _).mp),?_,?_⟩
    · exact fun he => hne fun g h => he g ((hH g).mpr (.inl h))
    · exact fun g hh => ((hH g).mp hh).elim (hg g) (hg' g)
  obtain ⟨e,he⟩ := h B K L u H hD
  have left (g : M) (h : belongs g G) : groundWindow L g f' q' N' :=
    hu' L hjL' g (hg g h).1 (hx g h)
  have right (g : M) (h : belongs g G') : groundWindow L g f q N :=
    hu L hjL g (hg' g h).1 (hx' g h)
  obtain ⟨hsol,hbad⟩ := he.restrict hw hΩ hb hU hq hN hl
    (fun r hr => (hB r).mpr (.inl hr)) ((hw.member_ordinal hK).1 N hNK) hlL hqu
    (fun g hg => (hH g).mpr (.inl hg)) (hbf.restrict haK)
    (fun g hH' hn => right g (((hH g).mp hH').resolve_left hn))
  obtain ⟨hsol',_⟩ := he.restrict hw hΩ hb hU hq' hN' hl'
    (fun r hr => (hB r).mpr (.inr hr)) ((hw.member_ordinal hK).1 N' hNK') hlL' hqu'
    (fun g hg => (hH g).mpr (.inr hg)) (hbf'.restrict haK')
    (fun g hH' hn => left g (((hH g).mp hH').resolve_right hn))
  refine ⟨e,hsol,hsol',fun m D hp t ht hn => ?_⟩
  obtain ⟨g,hg,hd⟩ := hbad m D hp t ht hn
  obtain ⟨he,_,_,hp',_,hLm,_⟩ := he
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  have hr := hΩ.row he hp
  exact hd.window hw (hr.2.2.2.2 t ht).1 hr.1 hLm (left g hg)

end Michael.Internal
