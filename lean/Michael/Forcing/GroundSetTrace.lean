module

public import Michael.Forcing.GroundFiniteSubsetsPreservation
public import Michael.Forcing.GroundTreeCompact

/-! # Traces on old sets and preservation of internal finite levels -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b w A : M} {G H : Set M}

def GroundSetTrace (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (hq : GroundGeneric Q S H) (hs : forcingOrder Q S b) (A : M)
    (X : hg.Extension ho.preorder) (Y : hq.Extension hs.preorder) : Prop :=
  isSubset X (hg.embed ho A) ∧ isSubset Y (hq.embed hs A) ∧
  ∀ a, belongs a A → (belongs (hg.embed ho a) X ↔ belongs (hq.embed hs a) Y)

namespace GroundSetTrace

variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {hq : GroundGeneric Q S H} {hs : forcingOrder Q S b}
  {X : hg.Extension ho.preorder} {Y Y' : hq.Extension hs.preorder}

theorem symm (h : GroundSetTrace hg ho hq hs A X Y) :
    GroundSetTrace hq hs hg ho A Y X :=
  ⟨h.2.1,h.1,fun a ha => (h.2.2 a ha).symm⟩

theorem unique (h : GroundSetTrace hg ho hq hs A X Y)
    (h' : GroundSetTrace hg ho hq hs A X Y') : Y = Y' := by
  let _ := hq.zfc hs
  apply extensionality
  intro y
  constructor
  · intro hy
    obtain ⟨a,ha,rfl⟩ := (hq.belongs_embed_iff hs y A).mp (h.2.1 y hy)
    exact (h'.2.2 a ha).mp ((h.2.2 a ha).mpr hy)
  · intro hy
    obtain ⟨a,ha,rfl⟩ := (hq.belongs_embed_iff hs y A).mp (h'.2.1 y hy)
    exact (h.2.2 a ha).mp ((h'.2.2 a ha).mpr hy)

theorem old (h : GroundSetTrace hg ho hq hs A X Y) {D : M}
    (he : X = hg.embed ho D) : Y = hq.embed hs D := by
  let _ := hq.zfc hs
  have hDA : isSubset D A := (hg.embed_subset ho D A).mp (he ▸ h.1)
  apply extensionality
  intro y
  constructor
  · intro hy
    obtain ⟨a,ha,rfl⟩ := (hq.belongs_embed_iff hs y A).mp (h.2.1 y hy)
    apply (hq.embed_mem hs a D).mpr
    apply (hg.embed_mem ho a D).mp
    exact he ▸ (h.2.2 a ha).mpr hy
  · intro hy
    obtain ⟨a,ha,rfl⟩ := (hq.belongs_embed_iff hs y D).mp hy
    exact (h.2.2 a (hDA a ha)).mp (he.symm ▸ (hg.embed_mem ho a D).mpr ha)

theorem finite (h : GroundSetTrace hg ho hq hs A X Y) (hw : omegaSet w)
    (hfin : groundFinite X (hg.embed ho w)) : groundFinite Y (hq.embed hs w) := by
  obtain ⟨D,he,hD,_⟩ := hg.finite_subset_old ho hw hfin h.1
  rw [h.old he]
  exact hq.embed_finite hs hD

theorem finiteLevels (h : GroundSetTrace hg ho hq hs A X Y) (hw : omegaSet w)
    (hfin : groundFiniteLevels X (hg.embed ho w)) : groundFiniteLevels Y (hq.embed hs w) := by
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  intro m hm
  obtain ⟨m,hm0,rfl⟩ := (hq.belongs_embed_iff hs m w).mp hm
  obtain ⟨D,hD,hDf⟩ := hfin (hg.embed ho m) ((hg.embed_mem ho m w).mpr hm0)
  have hDA : isSubset D (hg.embed ho A) := fun x hx => h.1 x ((hD x).mp hx).1
  obtain ⟨D0,rfl,hD0f,hD0A⟩ := hg.finite_subset_old ho hw hDf hDA
  refine ⟨hq.embed hs D0,?_,hq.embed_finite hs hD0f⟩
  intro s
  constructor
  · intro hsD
    obtain ⟨s0,hs0,rfl⟩ := (hq.belongs_embed_iff hs s D0).mp hsD
    obtain ⟨hsX,hsf⟩ := (hD (hg.embed ho s0)).mp ((hg.embed_mem ho s0 D0).mpr hs0)
    exact ⟨(h.2.2 s0 (hD0A s0 hs0)).mp hsX,
      hq.embed_function hs (hg.reflect_function ho hsf)⟩
  · rintro ⟨hsY,hsf⟩
    obtain ⟨s0,hs0A,rfl⟩ := (hq.belongs_embed_iff hs s A).mp (h.2.1 s hsY)
    apply (hq.embed_mem hs s0 D0).mpr
    apply (hg.embed_mem ho s0 D0).mp
    exact (hD (hg.embed ho s0)).mpr
      ⟨(h.2.2 s0 hs0A).mpr hsY,hg.embed_function ho (hq.reflect_function hs hsf)⟩

end GroundSetTrace

theorem GroundProjection.lift_subset {F : M} (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b) (hg : GroundGeneric P R G)
    {X : (hg.project ho.preorder hf).Extension hs.preorder}
    (hX : isSubset X ((hg.project ho.preorder hf).embed hs A)) :
    ∃! Y, GroundSetTrace (hg.project ho.preorder hf) hs hg ho A X Y := by
  let hq := hg.project ho.preorder hf
  obtain ⟨x,rfl⟩ := hq.interpret_surjective hs.preorder X
  obtain ⟨z,hz⟩ := hf.lift_trace ho hs A x
  obtain ⟨hzsub,hze⟩ := hz hg
  have ht : GroundSetTrace hq hs hg ho A (hq.interpret hs.preorder x)
      (hg.interpret ho.preorder z) := ⟨hX,hzsub,fun a ha => (hze a ha).symm⟩
  exact ⟨_,ht,fun _ h => h.unique ht⟩

end Michael.Internal
