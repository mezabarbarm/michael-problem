module

public import Michael.Forcing.GroundSetTrace

/-! # Compact tree interpretations between prefix and full extensions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b w A : M} {G H : Set M}

namespace GroundRealTrace

variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {hq : GroundGeneric Q S H} {hs : forcingOrder Q S b}
  {f : hg.Extension ho.preorder} {g : hq.Extension hs.preorder}

theorem finite_subset (h : GroundRealTrace hg ho hq hs w f g)
    (hw : omegaSet w) {s m : M} (hm : belongs m w) (hsf : functionGraph s m w)
    (hsub : isSubset (hg.embed ho s) f) : isSubset (hq.embed hs s) g := by
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  intro p hp
  obtain ⟨p0,hp0,rfl⟩ := (hq.belongs_embed_iff hs p s).mp hp
  obtain ⟨i,hi,a,ha,hpair⟩ := hsf.1 p0 hp0
  have hia : graphAt f (hg.embed ho i) (hg.embed ho a) :=
    ⟨hg.embed ho p0,hsub _ ((hg.embed_mem ho p0 s).mpr hp0),
      (hg.embed_pair ho p0 i a).mpr hpair⟩
  exact (graphAt_iff ((hq.embed_pair hs p0 i a).mpr hpair) g).mp
    ((h.2.2 i (hw.transitive m hm i hi) a ha).mp hia)

theorem branch (h : GroundRealTrace hg ho hq hs w f g)
    (hw : omegaSet w)
    {B K T : hg.Extension ho.preorder} {C D U : hq.Extension hs.preorder}
    (hT : GroundSetTrace hg ho hq hs A T U)
    (hC : baireSpace C (hq.embed hs w))
    (hK : groundBranches K B (hg.embed ho w) T)
    (hD : groundBranches D C (hq.embed hs w) U) (hfK : belongs f K) : belongs g D := by
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  refine (hD g).mpr ⟨(hC g).mpr h.2.1,?_⟩
  intro m hm
  obtain ⟨m,hm0,rfl⟩ := (hq.belongs_embed_iff hs m w).mp hm
  obtain ⟨s,hsT,hsf,hsub⟩ := ((hK f).mp hfK).2 _ ((hg.embed_mem ho m w).mpr hm0)
  obtain ⟨s0,hs0,rfl⟩ := (hg.belongs_embed_iff ho s A).mp (hT.1 s hsT)
  have hsf0 := hg.reflect_function ho hsf
  exact ⟨hq.embed hs s0,(hT.2.2 s0 hs0).mp hsT,hq.embed_function hs hsf0,
    h.finite_subset hw hm0 hsf0 hsub⟩

theorem branches_iff (h : GroundRealTrace hg ho hq hs w f g)
    (hw : omegaSet w)
    {B K T : hg.Extension ho.preorder} {C D U : hq.Extension hs.preorder}
    (hT : GroundSetTrace hg ho hq hs A T U)
    (hB : baireSpace B (hg.embed ho w)) (hC : baireSpace C (hq.embed hs w))
    (hK : groundBranches K B (hg.embed ho w) T)
    (hD : groundBranches D C (hq.embed hs w) U) : belongs f K ↔ belongs g D :=
  ⟨h.branch hw hT hC hK hD,h.symm.branch hw hT.symm hB hD hK⟩

end GroundRealTrace

theorem GroundProjection.lift_compact_tree {F : M} (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b) (hg : GroundGeneric P R G)
    (hw : omegaSet w)
    {B K T : (hg.project ho.preorder hf).Extension hs.preorder}
    (hB : baireSpace B ((hg.project ho.preorder hf).embed hs w))
    (hT : isSubset T ((hg.project ho.preorder hf).embed hs A))
    (hK : groundBranches K B ((hg.project ho.preorder hf).embed hs w) T)
    (hfin : groundFiniteLevels T ((hg.project ho.preorder hf).embed hs w))
    {C : hg.Extension ho.preorder} (hC : baireSpace C (hg.embed ho w)) :
    ∃ U D, GroundSetTrace (hg.project ho.preorder hf) hs hg ho A T U ∧
      groundBranches D C (hg.embed ho w) U ∧ baireCompact D C (hg.embed ho w) ∧
      ∀ f g, GroundRealTrace (hg.project ho.preorder hf) hs hg ho w f g →
        (belongs f K ↔ belongs g D) := by
  let _ := hg.zfc ho
  obtain ⟨U,hU,_⟩ := hf.lift_subset ho hs hg hT
  obtain ⟨D,hD,_⟩ := ground_branches C (hg.embed ho w) U
  exact ⟨U,D,hU,hD,hD.compact (hg.embed_omega ho hw) hC (hU.finiteLevels hw hfin),
    fun _ _ h => h.branches_iff hw hU hB hC hK hD⟩

end Michael.Internal
