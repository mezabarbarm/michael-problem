module

public import Michael.Ultra.GroundUltraGenericReading

/-! # The generic branch as a set of the actual internal extension

The ground stem function is read on the internal generic. This avoids
absoluteness assumptions about ultrafilters or infinite trees.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

namespace GroundGeneric
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

structure ultraBranch (w Ω L U : M) (z : hg.Extension ho.preorder) : Prop where
  fn : functionGraph z (hg.embed ho w) (hg.embed ho Ω)
  reads : ∀ x y, graphAt z x y ↔
    ∃ i e, groundStemReads G Ω w L U i e ∧ x = hg.embed ho i ∧ y = hg.embed ho e

set_option maxHeartbeats 900000 in
theorem ultra_branch (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t) :
    ∃ z, hg.ultraBranch ho w Ω L U z := by
  let _ := hg.zfc ho
  obtain ⟨_,_,hu,_,_,hp,hr,_⟩ := h
  obtain ⟨F,hF,hstem⟩ := ground_uniformize P (groundUltraTreeF 0 1 2 3 5 4) ![Ω,w,L,U] (by
    intro T ht
    obtain ⟨s,hs⟩ := (hp T).mp ht
    exact ⟨s,(realize_groundUltraTree _ _ _ _ _ _ _ _).mpr hs⟩)
  simp only [realize_groundUltraTree] at hstem
  obtain ⟨J,hJ⟩ := hg.generic_value ho
  let φ : Code 4 := exQ (exQ (belongsF 4 0 ⊓ (graphAtF 1 4 5 ⊓ graphAtF 5 2 3)))
  let r := fun x y : hg.Extension ho.preorder =>
    ∃ i e, groundStemReads G Ω w L U i e ∧ x = hg.embed ho i ∧ y = hg.embed ho e
  have he (x y : hg.Extension ho.preorder) :
      φ.Realize default (Fin.snoc (Fin.snoc ![J,hg.embed ho F] x) y) ↔ r x y := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
      realize_graphAt]
    change (∃ T s, belongs T J ∧ graphAt (hg.embed ho F) T s ∧ graphAt s x y) ↔ _
    constructor
    · rintro ⟨T,s,hT,hTs,hxy⟩
      obtain ⟨V,hV,rfl⟩ := (hJ T).mp hT
      obtain ⟨W,a,hWa,eq,rfl⟩ := (hg.graph_embed_iff ho F _ s).mp hTs
      obtain rfl := hg.embed_injective ho eq
      obtain ⟨i,e,hie,rfl,rfl⟩ := (hg.graph_embed_iff ho a x y).mp hxy
      exact ⟨i,e,⟨V,hV,a,hstem V a hWa,hie⟩,rfl,rfl⟩
    · rintro ⟨i,e,⟨T,hT,s,hs,hse⟩,rfl,rfl⟩
      obtain ⟨a,ha,_⟩ := hF.entry (hg.domain hT)
      have hTa : groundUltraTree Ω w L U a T := hstem T a ha
      obtain rfl := hs.stem_unique hTa
      exact ⟨_,_,(hJ _).mpr ⟨T,hT,rfl⟩,(hg.embed_graph ho F T s).mpr ha,
        (hg.embed_graph ho s i e).mpr hse⟩
  have bounds (x y : hg.Extension ho.preorder) (hxy : r x y) :
      belongs x (hg.embed ho w) ∧ belongs y (hg.embed ho Ω) := by
    obtain ⟨i,e,⟨T,_,s,hs,hse⟩,rfl,rfl⟩ := hxy
    obtain ⟨n,hn,hf⟩ := (hs.2 s hs.1).2.1.1
    have hin := (show functionOn s n from ⟨_,hf⟩).domain hse
    exact ⟨(hg.embed_mem ho i w).mpr (hw.transitive n hn i hin),
      (hg.embed_mem ho e Ω).mpr (hf.value hin hse)⟩
  obtain ⟨z,hz,hread⟩ := ground_definable_function (hg.embed ho w) (hg.embed ho Ω) φ
    ![J,hg.embed ho F] r he (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho x w).mp hx
      obtain ⟨e,he⟩ := hg.ultra_stem_reads hw hu.1 hp hr hi
      refine ⟨_,⟨i,e,he,rfl,rfl⟩,?_⟩
      rintro y ⟨j,d,hd,heq,rfl⟩
      obtain rfl := hg.embed_injective ho heq
      exact congrArg _ (hg.ultra_reading_unique hp hr hd he))
    (fun x _ y hxy => (bounds x y hxy).2)
  exact ⟨z,hz,fun x y => ⟨fun hxy =>
    (hread x ((show functionOn z _ from ⟨_,hz⟩).domain hxy) y).mp hxy,
    fun hxy => (hread x (bounds x y hxy).1 y).mpr hxy⟩⟩

end GroundGeneric
end Michael.Internal
