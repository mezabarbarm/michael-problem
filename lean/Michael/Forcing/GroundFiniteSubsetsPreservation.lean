module

public import Michael.Forcing.GroundFinitePreservation
public import Michael.Forcing.GroundBitValues

/-! # Internal finite subsets of old sets are old -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.GroundGeneric

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w A C : M} {G : Set M}
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem embed_finite {D : M} (hD : groundFinite D w) :
    groundFinite (hg.embed ho D) (hg.embed ho w) := by
  obtain ⟨i,hi,hDi⟩ := hD
  exact ⟨hg.embed ho i,(hg.embed_mem ho i w).mpr hi,hg.embed_embeds ho hDi⟩

theorem finite_subset_old (hw : omegaSet w) {D : hg.Extension ho.preorder}
    (hD : groundFinite D (hg.embed ho w)) (hDA : isSubset D (hg.embed ho A)) :
    ∃ D0 : M, D = hg.embed ho D0 ∧ groundFinite D0 w ∧ isSubset D0 A := by
  let _ := hg.zfc ho
  by_cases hne : ∃ x, belongs x D
  · obtain ⟨i,hi,hDi⟩ := hD
    obtain ⟨i,hi0,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hi
    obtain ⟨f,hf⟩ := hDi.enumeration hne
    obtain ⟨L,hL,_⟩ := ground_sequences A hw
    have hfL : belongs f (hg.embed ho L) :=
      ((hg.embed_sequences ho hw hL) f).mpr
        ⟨hg.embed ho i,(hg.embed_mem ho i w).mpr hi0,hf.1.widen hDA⟩
    obtain ⟨f0,_,rfl⟩ := (hg.belongs_embed_iff ho f L).mp hfL
    have hf0 := hg.reflect_function ho (hf.1.widen hDA)
    have hon : functionOn f0 i := ⟨A,hf0⟩
    obtain ⟨D0,hD0,_⟩ := hon.range
    have heq : D = hg.embed ho D0 := by
      apply extensionality
      intro y
      constructor
      · intro hy
        obtain ⟨x,_,hxy⟩ := hf.2 y hy
        obtain ⟨x0,y0,hxy0,_,rfl⟩ := (hg.graph_embed_iff ho f0 x y).mp hxy
        exact (hg.embed_mem ho y0 D0).mpr ((hD0 y0).mpr ⟨x0,hxy0⟩)
      · intro hy
        obtain ⟨y0,hy0,rfl⟩ := (hg.belongs_embed_iff ho y D0).mp hy
        obtain ⟨x0,hxy0⟩ := (hD0 y0).mp hy0
        exact hf.1.value ((hg.embed_mem ho x0 i).mpr (hon.domain hxy0))
          ((hg.embed_graph ho f0 x0 y0).mpr hxy0)
    refine ⟨D0,heq,(groundFinite.omega_member hi0).image (hon.onto hD0),?_⟩
    apply (hg.embed_subset ho D0 A).mp
    exact heq ▸ hDA
  · obtain ⟨e,_,he⟩ := hw.1.1
    have heD : isEmptySet D := fun x hx => hne ⟨x,hx⟩
    exact ⟨e,heD.unique (hg.embed_empty ho he),groundFinite.empty hw he,
      fun x hx => (he x hx).elim⟩

theorem embed_finiteSubsets (hw : omegaSet w) (hC : groundFiniteSubsets C A w) :
    groundFiniteSubsets (hg.embed ho C) (hg.embed ho A) (hg.embed ho w) := by
  intro D
  constructor
  · intro hD
    obtain ⟨D0,hD0,rfl⟩ := (hg.belongs_embed_iff ho D C).mp hD
    obtain ⟨hDA,hfin⟩ := (hC D0).mp hD0
    exact ⟨(hg.embed_subset ho D0 A).mpr hDA,hg.embed_finite ho hfin⟩
  · rintro ⟨hDA,hfin⟩
    obtain ⟨D0,rfl,hfin0,hD0A⟩ := hg.finite_subset_old ho hw hfin hDA
    exact (hg.embed_mem ho D0 C).mpr ((hC D0).mpr ⟨hD0A,hfin0⟩)

end Michael.Internal.GroundGeneric
