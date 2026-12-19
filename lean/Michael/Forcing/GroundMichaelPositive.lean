module

public import Michael.Forcing.GroundMichaelPositiveLindelof
public import Michael.Forcing.GroundBaire
public import Michael.Forcing.GroundModelOrdinals
public import Michael.Forcing.GroundRelativeConsistency

/-! # The positive direction of the internal Michael sentence

For each point of the product choose a basic rectangle meeting the graph
of F only in the row of that point. All open sets meeting the graph in
boundedly many rows form a cover. A countable subcover would bound K
inside itself. This proof uses CH in the structure, not ambient CH. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {B w K F T U V A C a b e g f n m S P X D : M}

private theorem cylinder_rectangle (ht : groundMichaelTopology F K w T)
    (hp : cartesian P K B) (hu : belongs U T) (hm : belongs m w) (f : M) :
    ∃ V, productOpen V P K T B w ∧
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

theorem groundMichaelTopology.local_rectangle (ht : groundMichaelTopology F K w T)
    (hw : omegaSet w) (hB : baireSpace B w) (hF : functionGraph F K B)
    (hp : cartesian P K B) (ha : belongs a K) (hf : belongs f B) :
    ∃ U, productOpen U P K T B w ∧ graphAt U a f ∧
      ∀ i g, graphAt F i g → graphAt U i g → i = a := by
  by_cases hn : belongs a w
  · obtain ⟨n,hnw,hfn,_⟩ := ((hB f).mp hf).2 a hn
    obtain ⟨s,hs,has⟩ := hw.1.2 a hn
    obtain ⟨V,hv,hav,hy⟩ := ht.neighborhood hn ha hnw
    obtain ⟨U,hu,he⟩ := cylinder_rectangle ht hp hv hs f
    refine ⟨U,hu,(he _ _).mpr ⟨hav,hf,samePrefix.refl _ _⟩,?_⟩
    intro i g hig huig
    obtain ⟨hi,hg,hfg⟩ := (he i g).mp huig
    rcases hy i hi with e | ⟨hiK,_,r,u,hir,hru,hnu⟩
    · exact e
    obtain rfl := hF.single hiK hig hir
    have hgn := (hfg _ ((has a).mpr (.inr rfl)) n).mp hfn
    obtain rfl := ((hB g).mp hg).single hn hgn hru
    exact (ground_not_self _ hnu).elim
  · obtain ⟨V,hv⟩ := doubleton_exists a a
    have hV := singleton_iff.mpr hv
    have hvT : belongs V T := by
      refine (ht V).mpr ⟨?_,?_⟩
      · intro i hi
        exact ((hV i).mp hi).symm ▸ ha
      · intro i hi hiV
        exact (hn (((hV i).mp hiV) ▸ hi)).elim
    obtain ⟨z,hz,_⟩ := hw.1.1
    obtain ⟨U,hu,he⟩ := cylinder_rectangle ht hp hvT hz f
    exact ⟨U,hu,(he _ _).mpr ⟨(hV a).mpr rfl,hf,samePrefix.refl _ _⟩,
      fun i g _ h => (hV i).mp ((he i g).mp h).1⟩

theorem groundMichaelTopology.not_product (ht : groundMichaelTopology F K w T)
    (hw : omegaSet w) (hB : baireSpace B w) (hK : groundHartogs w K)
    (hF : functionGraph F K B) : ¬productLindelof K T B w := by
  rintro ⟨P,S,hp,hs,_,hl⟩
  let φ : Code 4 := belongsF 3 0 ⊓ allQ (allQ (impQ
    (graphAtF 1 4 5 ⊓ graphAtF 2 4 5) (belongsF 4 3)))
  have hφ (U b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![K,F] U) b) ↔
      belongs b K ∧ ∀ i g, graphAt F i g ∧ graphAt U i g → belongs i b := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    rfl
  obtain ⟨C,hC⟩ := ground_separate S (exQ φ) ![K,F]
  simp only [exQ,BoundedFormula.realize_ex,hφ] at hC
  have hc : covers P C := by
    intro p h
    obtain ⟨a,ha,f,hf,hpair⟩ := (hp p).mp h
    obtain ⟨U,hu,haf,he⟩ := ht.local_rectangle hw hB hF hp ha hf
    obtain ⟨b,hb⟩ := ground_successor a
    refine ⟨U,(hC U).mpr ⟨(hs U).mpr hu,b,hK.limit hw.indexSize ha hb,?_⟩,
      (graphAt_iff hpair U).mp haf⟩
    exact fun i g hig => (hb i).mpr (.inr (he i g hig.1 hig.2))
  obtain ⟨D,hDC,hDw,hD⟩ := hl C ⟨fun U hu => ((hC U).mp hu).1,hc⟩
  obtain ⟨t,⟨Y,hY⟩,he⟩ := ground_uniformize D φ ![K,F] (by
    intro U hu
    simp only [hφ]
    exact ((hC U).mp (hDC U hu)).2)
  simp only [hφ] at he
  have htK := hY.restrict_range (C := K) fun i j h => (he i j h).1
  obtain ⟨b,hb,hbound⟩ := hK.bounded hw.indexSize hDw htK
  obtain ⟨g,hg,hbg,_⟩ := hF.2 b hb
  obtain ⟨p,hpair⟩ := pairCode_exists b g
  obtain ⟨U,hu,hpU⟩ := hD p ((hp p).mpr ⟨b,hb,g,hg,hpair⟩)
  obtain ⟨c,_,huc,_⟩ := htK.2 U hu
  have hbc := (he U c huc).2 b g ⟨hbg,p,hpU,hpair⟩
  exact ground_not_self b ((hK.cardinal.1.member hb).1 c (hbound U c huc) b hbc)

/-- The positive half holds in every model of ZFC + CH, even if the model
has nonstandard natural numbers. No extra separation axiom is in noMichaelF. -/
theorem michael_of_internal_CH (hch : continuumHypothesis M) : ¬noMichael M := by
  rintro ⟨w,B,hw,hB,hm⟩
  obtain ⟨w',W,K,_,hw',hW,hK,_,_,hWK⟩ := ground_ch_cardinals hch
  have e : w' = w := extensionality fun i => ⟨hw'.2 w hw.1 i,hw.2 w' hw'.1 i⟩
  subst w'
  have hbb : groundFunctions B w w := hB
  have hbK := (hbb.countable_code hw (embeds.refl w) (embeds.refl w) hW).trans hWK
  obtain ⟨F,hF⟩ := ground_escaping hw hB hK hbK
  obtain ⟨T,hT,ht⟩ := ground_michael_topology hw hB hF.1
  exact hT.not_product hw hB hK hF.1 (hm K T ⟨ht,hT.lindelof hw hB hK hF⟩)

theorem michael_positive (M : Type u) [language.Structure M] (hz : M ⊨ zfcCH) : ¬noMichael M := by
  obtain ⟨hzfc,hch⟩ := (model_zfcCH_iff M).mp hz
  let _ := hzfc
  exact michael_of_internal_CH hch

theorem michael_relative_satisfiability_of_negative (hbase : zfcCH.IsSatisfiable)
    (hneg : ∀ (M : Type) [language.Structure M] [Countable M], M ⊨ zfcCH → groundExtension M) :
    (insert noMichaelF.not ZFC.theory).IsSatisfiable ∧
      (insert noMichaelF ZFC.theory).IsSatisfiable :=
  michael_relative_satisfiability hbase (fun M _ _ h => michael_positive M h) hneg

end Michael.Internal
