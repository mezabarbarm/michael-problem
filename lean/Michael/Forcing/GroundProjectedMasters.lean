module

public import Michael.Forcing.GroundBitTransport
public import Michael.Forcing.GroundMasterCapture
public import Michael.Forcing.GroundImageCardinality

/-! # Countable masters transfer to a surjective projection -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R Q S F w D B : M}

theorem groundGraphPreimage.dense (h : groundGraphPreimage P F D B)
    (hf : GroundProjection F P R Q S) (ho : preorderOn P R)
    (hd : groundDense Q S D) : groundDense P R B := by
  refine ⟨fun p hp => ((h p).mp hp).1,?_⟩
  intro p hp
  obtain ⟨a,ha,hpa,_⟩ := hf.graph.2 p hp
  obtain ⟨b,hb,hba⟩ := hd.2 a ha
  obtain ⟨q,hqp,hqb⟩ := hf.lift hpa hba
  exact ⟨q,(h.read hf.graph hqb).mpr hb,hqp⟩

theorem GroundProjection.masters (hf : GroundProjection F P R Q S)
    (ho : preorderOn P R) (honto : surjectiveGraph F P Q)
    (hm : groundMasterSupply P R w) : groundMasterSupply Q S w := by
  intro a ha E hE hden
  obtain ⟨A,J,hJ,he⟩ := ground_function E (groundGraphPreimageF 0 1 2 3) ![P,F] (by
    intro D _
    simp only [realize_groundGraphPreimage]
    exact ground_graph_preimage P F D)
  simp only [realize_groundGraphPreimage] at he
  have hA : embeds A w := hJ.reverse.trans hE
  have hAdense : groundDenseFamily P R A := by
    intro B hB
    obtain ⟨D,hD,hDB⟩ := hJ.2 B hB
    exact ((he D hD B).mp hDB).dense hf ho (hden D hD)
  obtain ⟨p,hp,hpa⟩ := honto.2 a ha
  obtain ⟨q,U,hqp,hU,hmaster⟩ := hm p hp A hA hAdense
  obtain ⟨c,_,hqc,_⟩ := hf.graph.2 q (ho.2.1 _ _ hqp).1
  obtain ⟨V,hV'⟩ := ground_separate U (belongsF 1 0) ![P]
  have hV (d : M) : belongs d V ↔ belongs d U ∧ belongs d P := by
    simp only [hV',realize_belongs]
    rfl
  have hVP : isSubset V P := fun d hd => ((hV d).mp hd).2
  have hVU : isSubset V U := fun d hd => ((hV d).mp hd).1
  obtain ⟨Y,hY,_⟩ := ground_graph_image hf.graph hVP
  refine ⟨c,Y,hf.mono hqc hpa hqp,(hY.embeds hf.graph hVP).trans (hU.of_subset hVU),?_⟩
  intro D hDE r hrc
  obtain ⟨r',hrq,hr'r⟩ := hf.lift hqc hrc
  obtain ⟨B,hBA,hDB,_⟩ := hJ.1.2 D hDE
  have hpre : groundGraphPreimage P F D B := (he D hDE B).mp hDB
  obtain ⟨d,hdU,hdB,z,hzr,hzd⟩ := hmaster B hBA r' hrq
  have hdP := ((hpre d).mp hdB).1
  obtain ⟨e,_,hde,_⟩ := hf.graph.2 d hdP
  obtain ⟨s,_,hzs,_⟩ := hf.graph.2 z (ho.2.1 _ _ hzr).1
  exact ⟨e,(hY e).mpr ⟨d,(hV d).mpr ⟨hdU,hdP⟩,hde⟩,
    (hpre.read hf.graph hde).mp hdB,s,hf.mono hzs hr'r hzr,hf.mono hzs hde hzd⟩

end Michael.Internal
