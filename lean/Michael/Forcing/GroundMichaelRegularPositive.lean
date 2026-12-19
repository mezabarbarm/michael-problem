module

public import Michael.Forcing.GroundMichaelConcentration

/-! # A regular T1 Michael space in every model of ZFC + CH

The set of finite sequences replaces the rationals. Every basic rectangle
constructed at a finite sequence misses the diagonal of the infinite words.
At an infinite word, isolating its row leaves at most one diagonal point.
Repeated values of the escaping family cause no problem: each fibre is
bounded in the first uncountable ordinal. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {B w K F T U V A C a b e g f n m S P X D i j k l s t x y z u r d : M}

private theorem word_rectangle (ht : groundWordTopology X w T)
    (hp : cartesian P X B) (hu : belongs U T) (hm : belongs m w) (f : M) :
    ∃ V, productOpen V P X T B w ∧
      ∀ a g, graphAt V a g ↔ belongs a U ∧ belongs g B ∧ samePrefix f g m := by
  obtain ⟨C,hC,_⟩ := ground_cylinder B f m
  obtain ⟨V,hV,_⟩ := ground_product U C
  have hv : cartesian V U C := hV
  have he (a g : M) : graphAt V a g ↔ belongs a U ∧ belongs g B ∧ samePrefix f g m :=
    (hv.graphAt_iff a g).trans (and_congr_right fun _ => hC g)
  refine ⟨V,⟨?_,?_⟩,he⟩
  · intro p h
    obtain ⟨a,ha,g,hg,hp'⟩ := (hv p).mp h
    exact (hp p).mpr ⟨a,((ht U).mp hu).1 _ ha,g,((hC g).mp hg).1,hp'⟩
  · intro a _ g _ hag
    obtain ⟨ha,_,hfg⟩ := (he a g).mp hag
    exact ⟨U,hu,ha,m,hm,fun y hy x hx hgx => (he y x).mpr ⟨hy,hx,hfg.trans hgx⟩⟩


private theorem groundWordTopology.word_rectangle_bound
    (ht : groundWordTopology X w T) (hw : omegaSet w) (hB : baireSpace B w)
    (hK : groundHartogs w K) (hF : groundEscaping F K B w) (hS : groundSequences S w w)
    (hX : groundWordSpace X S F) (hp : cartesian P X B) (ha : belongs a X) (hf : belongs f B) :
    ∃ U, productOpen U P X T B w ∧ graphAt U a f ∧
      ∃ b, belongs b K ∧ ∀ i g, graphAt F i g ∧ graphAt U g g → belongs i b := by
  rcases (hX a).mp ha with h | ⟨l,hla⟩
  · obtain ⟨i,hi,hai⟩ := (hS a).mp h
    obtain ⟨n,hn,hfn,_⟩ := ((hB f).mp hf).2 i hi
    obtain ⟨j,hj,hij⟩ := hw.1.2 i hi
    obtain ⟨V,hv,hV⟩ := ht.basic hai hn
    obtain ⟨U,hu,he⟩ := word_rectangle ht hp hv hj f
    refine ⟨U,hu,(he _ _).mpr ⟨(hV a).mpr ⟨ha,.inl rfl⟩,hf,samePrefix.refl _ _⟩,
      w,hK.above hw.ordinal,?_⟩
    rintro k g ⟨_,hgg⟩
    obtain ⟨hgv,hg,hfg⟩ := (he g g).mp hgg
    have hgb := (hB g).mp hg
    rcases ((hV g).mp hgv).2 with e | ⟨_,u,hgu,hnu⟩
    · subst g
      exact (ground_not_self _ ((hai.domain_unique hgb) ▸ hi)).elim
    · have hgn := (hfg i ((hij i).mpr (.inr rfl)) n).mp hfn
      exact (ground_not_self u ((hgb.single hi hgn hgu) ▸ hnu)).elim
  · have hFK : functionOn F K := ⟨B,hF.1⟩
    have haB := hF.1.value (hFK.domain hla) hla
    obtain ⟨V,hv,hV⟩ := ht.isolated ha ((hB a).mp haB)
    obtain ⟨z,hz,_⟩ := hw.1.1
    obtain ⟨U,hu,he⟩ := word_rectangle ht hp hv hz f
    obtain ⟨b,hb,escape⟩ := hF.2 a haB
    obtain ⟨d,hd⟩ := ground_successor b
    refine ⟨U,hu,(he _ _).mpr ⟨(hV _).mpr rfl,hf,samePrefix.refl _ _⟩,
      d,hK.limit hw.indexSize hb hd,?_⟩
    rintro i g ⟨hig,hgg⟩
    have e := (hV g).mp ((he g g).mp hgg).1
    subst g
    have hi := hFK.domain hig
    rcases ground_ordinal_compare (hK.cardinal.1.member hi) (hK.cardinal.1.member hb)
      with hi'|hi'|hi'
    · exact (hd i).mpr (.inl hi')
    · exact (hd i).mpr (.inr hi')
    · obtain ⟨n,hn,u,v,hu,hv,huv⟩ := escape i hi hi' a hig
      exact (ground_not_self v ((((hB _).mp haB).single hn hu hv) ▸ huv)).elim

theorem groundWordTopology.not_product (ht : groundWordTopology X w T)
    (hw : omegaSet w) (hB : baireSpace B w) (hK : groundHartogs w K)
    (hF : groundEscaping F K B w) (hS : groundSequences S w w)
    (hX : groundWordSpace X S F) : ¬productLindelof X T B w := by
  rintro ⟨P,S',hp,hs,_,hl⟩
  let φ : Code 4 := belongsF 3 0 ⊓ allQ (allQ (impQ
    (graphAtF 1 4 5 ⊓ graphAtF 2 5 5) (belongsF 4 3)))
  have hφ (U b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![K,F] U) b) ↔
      belongs b K ∧ ∀ i g, graphAt F i g ∧ graphAt U g g → belongs i b := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    rfl
  obtain ⟨C,hC⟩ := ground_separate S' (exQ φ) ![K,F]
  simp only [exQ,BoundedFormula.realize_ex,hφ] at hC
  have hc : covers P C := by
    intro p h
    obtain ⟨a,ha,f,hf,hpair⟩ := (hp p).mp h
    obtain ⟨U,hu,haf,b,hb,he⟩ := ht.word_rectangle_bound hw hB hK hF hS hX hp ha hf
    exact ⟨U,(hC U).mpr ⟨(hs U).mpr hu,b,hb,he⟩,(graphAt_iff hpair U).mp haf⟩
  obtain ⟨D,hDC,hDw,hD⟩ := hl C ⟨fun U hu => ((hC U).mp hu).1,hc⟩
  obtain ⟨t,⟨Y,hY⟩,he⟩ := ground_uniformize D φ ![K,F] (by
    intro U hu
    simp only [hφ]
    exact ((hC U).mp (hDC U hu)).2)
  simp only [hφ] at he
  have htK := hY.restrict_range (C := K) fun i j h => (he i j h).1
  obtain ⟨b,hb,hbound⟩ := hK.bounded hw.indexSize hDw htK
  obtain ⟨g,hg,hbg,_⟩ := hF.1.2 b hb
  obtain ⟨p,hpair⟩ := pairCode_exists g g
  obtain ⟨U,hu,hpU⟩ := hD p ((hp p).mpr ⟨g,(hX g).mpr (.inr ⟨b,hbg⟩),g,hg,hpair⟩)
  obtain ⟨c,_,huc,_⟩ := htK.2 U hu
  have hbc := (he U c huc).2 b g ⟨hbg,p,hpU,hpair⟩
  exact ground_not_self b ((hK.cardinal.1.member hb).1 c (hbound U c huc) b hbc)


theorem regular_michael_of_internal_CH (hch : continuumHypothesis M)
    (hw : omegaSet w) (hB : baireSpace B w) :
    ∃ X T, topology X T ∧ groundClosedSingletons X T ∧ groundClopenBase X T ∧
      lindelof X T w ∧ ¬productLindelof X T B w := by
  obtain ⟨w',W,K,_,hw',hW,hK,_,_,hWK⟩ := ground_ch_cardinals hch
  have e : w' = w := extensionality fun i => ⟨hw'.2 w hw.1 i,hw.2 w' hw'.1 i⟩
  subst w'
  have hbb : groundFunctions B w w := hB
  have hbK := (hbb.countable_code hw (embeds.refl w) (embeds.refl w) hW).trans hWK
  obtain ⟨F,hF⟩ := ground_escaping hw hB hK hbK
  obtain ⟨S,hS,_⟩ := ground_sequences w hw
  obtain ⟨X,hX⟩ := ground_word_space hF.1 S
  have hx := hX.word_set hS hB hF.1
  obtain ⟨T,hT,ht⟩ := ground_word_topology hw hx
  exact ⟨X,T,ht,hT.t1 hw hx,hT.clopen_base hw hx,hT.lindelof hw hS hB hK hF hX,
    hT.not_product hw hB hK hF hS hX⟩

end Michael.Internal
