module

public import Michael.Ultra.GroundUltraGenericPruning
public import Michael.Forcing.GroundHistories

/-! # Eventual generic acceptance of an internally chosen family of successors -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e F : M} {G : Set M}

def groundUltraEdgesAfter (n F u : M) : Prop :=
  ∀ j e v A, ¬belongs j n → graphAt u j e → groundRestriction v u j →
    graphAt F v A → belongs e A

def groundUltraEdgesAfterF {k : ℕ} (n F u : Fin k) : Code k :=
  let l (i : Fin k) := i.castSucc.castSucc.castSucc.castSucc
  let j := (Fin.last k).castSucc.castSucc.castSucc
  let e := (Fin.last (k+1)).castSucc.castSucc
  let v := (Fin.last (k+2)).castSucc
  let A := Fin.last (k+3)
  allQ <| allQ <| allQ <| allQ <| impQ (notQ (belongsF j (l n))) <|
    impQ (graphAtF (l u) j e) <| impQ (groundRestrictionF v (l u) j) <|
      impQ (graphAtF (l F) v A) (belongsF e A)

omit [M ⊨ ZFC.theory] in
theorem realize_groundUltraEdgesAfter {k : ℕ} (n F u : Fin k) (e : Empty → M) (z : Fin k → M) :
    (groundUltraEdgesAfterF n F u).Realize e z ↔ groundUltraEdgesAfter (z n) (z F) (z u) := by
  simp only [groundUltraEdgesAfterF,groundUltraEdgesAfter,allQ,impQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    realize_belongs,realize_graphAt,realize_groundRestriction,Fin.snoc_last,Fin.snoc_castSucc]

private theorem restriction_prefix {v u j k B : M} (h : groundRestriction v u j)
    (hu : functionGraph u k B) (hj : isSubset j k) :
    functionGraph v j B := by
  obtain ⟨C,hC⟩ := h.1
  exact (show functionOn v j from ⟨C,hC⟩).bounded_by
    (fun p y hv => hu.value (hj p ((show functionOn v j from ⟨C,hC⟩).domain hv)) (hv.mono h.2))

private theorem restriction_before {v u z j k m B : M} (h : groundRestriction v z j)
    (hu : functionGraph u k B) (hz : functionGraph z m B) (huz : isSubset u z)
    (hj : isSubset j k) : groundRestriction v u j := by
  obtain ⟨v',hv',_⟩ := (show functionOn u k from ⟨B,hu⟩).restrict hj
  obtain rfl := h.unique ⟨B,hz⟩ ⟨hv'.1,fun p hp => huz p (hv'.2 p hp)⟩
  exact hv'

theorem groundUltraTree.prune_edges (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hU : ultrafilterOn Ω U)
    (hF : ∀ v A, graphAt F v A → belongs A U)
    (hsingle : ∀ v A B, graphAt F v A → graphAt F v B → A = B) :
    ∃ D, groundUltraTree Ω w L U s D ∧ isSubset D T ∧
      ∃ n, belongs n w ∧ ∀ u, belongs u D → groundUltraEdgesAfter n F u := by
  obtain ⟨n,hn,hns⟩ := (hT.2 s hT.1).2.1.1
  obtain ⟨D,hD⟩ := ground_separate T (groundUltraEdgesAfterF 0 1 2) ![n,F]
  simp only [realize_groundUltraEdgesAfter] at hD
  refine ⟨D,⟨(hD s).mpr ⟨hT.1,fun j _ _ _ hj he _ _ =>
    (hj ((show functionOn s n from ⟨_,hns⟩).domain he)).elim⟩,?_⟩,
    fun u hu => ((hD u).mp hu).1,n,hn,fun u hu => ((hD u).mp hu).2⟩
  intro u hu
  obtain ⟨hut,hua⟩ := (hD u).mp hu
  obtain ⟨hsub,hword,hc,B,hB,hbe⟩ := hT.2 u hut
  refine ⟨hsub,hword,?_,?_⟩
  · intro v hv hsv hvu
    refine (hD v).mpr ⟨hc v hv hsv hvu,?_⟩
    intro i e z A hi he hr hqa
    exact hua i e z A hi (he.mono hvu) ⟨hr.1,fun p hp => hvu p (hr.2 p hp)⟩ hqa
  let Q := fun e => ∀ A, graphAt F u A → belongs e A
  have hObtain : ∃ C, belongs C U ∧ ∀ e, belongs e C → belongs e B ∧ Q e := by
    by_cases hh : ∃ A, graphAt F u A
    · obtain ⟨A,hA⟩ := hh
      obtain ⟨C,hC,hBC⟩ := hU.intersection B A hB (hF u A hA)
      exact ⟨C,hC,fun e he => ⟨((hBC e).mp he).1,fun A' hA' =>
        (hsingle u A A' hA hA') ▸ ((hBC e).mp he).2⟩⟩
    · exact ⟨B,hB,fun e he => ⟨he,fun A hA => (hh ⟨A,hA⟩).elim⟩⟩
  obtain ⟨C,hC,hgood⟩ := hObtain
  refine ⟨C,hC,?_⟩
  intro e he
  obtain ⟨heb,heq⟩ := hgood e he
  obtain ⟨v,hv,hvt⟩ := hbe e heb
  refine ⟨v,hv,(hD v).mpr ⟨hvt,?_⟩⟩
  obtain ⟨i,j,hui,hij,hvj,huv,hve⟩ := hv
  have hv' : functionOn v j := ⟨_,hvj⟩
  rcases (hT.2 u hut).2.1.1 with ⟨i',hi',hui'⟩
  obtain rfl := hui.domain_unique hui'
  intro k d x A hk hvd hr hA
  rcases (hij k).mp (hv'.domain hvd) with hki|rfl
  · obtain ⟨b,_,hub,_⟩ := hui.2 k hki
    obtain rfl := hv'.single hvd (hub.mono huv)
    exact hua k d x A hk hub
      (restriction_before hr hui hvj huv ((hw.member_ordinal hi').1 k hki)) hA
  · obtain rfl := hv'.single hvd hve
    obtain rfl := hr.unique hv' ⟨⟨_,hui⟩,huv⟩
    exact heq A hA

namespace GroundGeneric
variable (hg : GroundGeneric P R G)
include hg

theorem ultra_eventually_edges (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    (hTG : T ∈ G) (hF : functionGraph F T U) :
    ∃ n, belongs n w ∧ ∀ i e, ¬belongs i n → groundStemReads G Ω w L U i e →
      ∃ K, K ∈ G ∧ ∃ u v A, belongs u K ∧ graphAt u i e ∧ groundRestriction v u i ∧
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
  obtain ⟨u,hu,hue⟩ := hg.ultra_reading_node hp hr he hKG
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
  obtain ⟨v,hv,_⟩ := huon.restrict ((hw.member_ordinal hm).1 i him)
  have hvw : groundFiniteSequence v Ω w := ⟨i,hiw,
    restriction_prefix hv hum ((hw.member_ordinal hm).1 i him)⟩
  have hsv : isSubset st v := by
    obtain ⟨z,hz,_⟩ := hv.1.restrict hdi
    have hst : groundRestriction st u d := ⟨⟨_,hsd⟩,(hT.2 u huT).1⟩
    obtain rfl := hst.unique huon (hz.trans hv)
    exact hz.2
  have hvT := (hT.2 u huT).2.2.1 v hvw hsv hv.2
  obtain ⟨A,_,hA,_⟩ := hF.2 v hvT
  exact ⟨K,hKG,u,v,A,hu,hue,hv,hvT,hA,
    ha u huJ i e v A (fun hin => hi (hnb i hin)) hue hv hA⟩

end GroundGeneric
end Michael.Internal
