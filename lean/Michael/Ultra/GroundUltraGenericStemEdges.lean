module

public import Michael.Ultra.GroundUltraGenericEdges

/-! # The selected edge lies on a stem, not on an arbitrary node -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

namespace GroundGeneric
variable (hg : GroundGeneric P R G) {F : M}
include hg

theorem ultra_eventually_stem_edges (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    (hTG : T ∈ G) (hF : functionGraph F T U) :
    ∃ n, belongs n w ∧ ∀ i e, ¬belongs i n → groundStemReads G Ω w L U i e →
      ∃ K, K ∈ G ∧ ∃ u v A, groundUltraTree Ω w L U u K ∧ graphAt u i e ∧ groundRestriction v u i ∧
        belongs v T ∧ graphAt F v A ∧ belongs e A := by
  obtain ⟨_,_,hu,_,_,hp,hr,_⟩ := h
  obtain ⟨st,hT⟩ := (hp T).mp (hg.domain hTG)
  obtain ⟨d,hd,hsd⟩ := (hT.2 st hT.1).2.1.1
  obtain ⟨D,hD⟩ := ground_separate P (exQ (belongsF 3 0 ⊓
    allQ (impQ (belongsF 4 2) (groundUltraEdgesAfterF 3 1 4)))) ![w,F]
  simp only [exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,
    realize_groundUltraEdgesAfter] at hD
  have hh : functionOn F T := ⟨_,hF⟩
  have hd' : groundDense P R D := by
    refine ⟨fun K h => ((hD K).mp h).1,?_⟩
    intro K hk
    obtain ⟨s,hK⟩ := (hp K).mp hk
    obtain ⟨J,hJ,hJK,z,hz,hz'⟩ := hK.prune_edges hw hu.1
      (fun v A hv => hF.value (hh.domain hv) hv) (fun _ _ _ => hh.single)
    have hpJ := (hp J).mpr ⟨s,hJ⟩
    exact ⟨J,(hD J).mpr ⟨hpJ,z,hz,hz'⟩,(hr.at_iff J K).mpr ⟨hpJ,hk,hJK⟩⟩
  obtain ⟨J,hJG,hJD⟩ := hg.meet D hd'
  obtain ⟨_,n,hn,ha⟩ := (hD J).mp hJD
  obtain ⟨b,hb,hnb,hdb⟩ := hw.bound_step hn hd
  obtain ⟨K,hKG,hKJ,hKT⟩ := hg.directed hJG hTG
  refine ⟨b,hb,?_⟩
  intro i e hi he
  obtain ⟨Q,hQG,s,hs,hse⟩ := he
  obtain ⟨K',hK'G,hK'K,hK'Q⟩ := hg.directed hKG hQG
  obtain ⟨u,hU⟩ := (hp K').mp (hg.domain hK'G)
  have hu := ((hr.at_iff K' K).mp hK'K).2.2 _ hU.1
  have hue := hse.mono (hs.2 u (((hr.at_iff K' Q).mp hK'Q).2.2 _ hU.1)).1
  have huT := ((hr.at_iff K T).mp hKT).2.2 _ hu
  have huJ := ((hr.at_iff K J).mp hKJ).2.2 _ hu
  obtain ⟨m,hm,hum⟩ := (hT.2 u huT).2.1.1
  have huon : functionOn u m := ⟨_,hum⟩
  have him := huon.domain hue
  have hiw := hw.transitive m hm i him
  have hdi : isSubset d i := by
    rcases ground_ordinal_compare (hw.member_ordinal hd) (hw.member_ordinal hiw) with x|rfl|x
    · exact (hw.member_ordinal hiw).1 d x
    · exact fun _ => id
    · exact (hi ((hw.member_ordinal hb).1 d hdb i x)).elim
  obtain ⟨v,hvw,hv⟩ := groundFiniteSequence.restrict hum ((hw.member_ordinal hm).1 i him) hiw
  have hsv : isSubset st v := by
    obtain ⟨z,hz,_⟩ := hv.1.restrict hdi
    have hst : groundRestriction st u d := ⟨⟨_,hsd⟩,(hT.2 u huT).1⟩
    obtain rfl := hst.unique huon (hz.trans hv)
    exact hz.2
  have hvT := (hT.2 u huT).2.2.1 v hvw hsv hv.2
  obtain ⟨A,_,hA,_⟩ := hF.2 v hvT
  exact ⟨K',hK'G,u,v,A,hU,hue,hv,hvT,hA,
    ha u huJ i e v A (fun hin => hi (hnb i hin)) hue hv hA⟩

end GroundGeneric
end Michael.Internal
