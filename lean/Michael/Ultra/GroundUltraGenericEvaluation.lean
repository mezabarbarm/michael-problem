module

public import Michael.Ultra.GroundUltraGenericIntervals

/-! # Reading a ground table on each finite initial segment of the generic -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

namespace GroundGeneric
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {z : hg.Extension ho.preorder} {C : M}

theorem ultraBranch.stem_subset (hz : hg.ultraBranch ho w Ω L U z)
    (hT : T ∈ G) (hs : groundUltraTree Ω w L U s T) : isSubset (hg.embed ho s) z := by
  let _ := hg.zfc ho
  obtain ⟨_,_,hf⟩ := (hs.2 s hs.1).2.1.1
  intro p hp
  obtain ⟨p,hp0,rfl⟩ := (hg.belongs_embed_iff ho p s).mp hp
  obtain ⟨i,_,e,_,hpair⟩ := hf.1 p hp0
  exact (graphAt_iff ((hg.embed_pair ho p i e).mpr hpair) z).mp
    ((hz.reads _ _).mpr ⟨i,e,⟨T,hT,s,hs,p,hp0,hpair⟩,rfl,rfl⟩)

theorem ultraBranch.stem_restrict (hz : hg.ultraBranch ho w Ω L U z)
    (hT : T ∈ G) {u : M} (hu : groundUltraTree Ω w L U u T)
    (hs : groundRestriction s u i) : groundRestriction (hg.embed ho s) z (hg.embed ho i) := by
  obtain ⟨⟨B,hf⟩,hsu⟩ := hs
  exact ⟨⟨_,hg.embed_function ho hf⟩,fun p hp =>
    hz.stem_subset hT hu p ((hg.embed_subset ho s u).mpr hsu p hp)⟩

theorem ultraBranch.segment (hz : hg.ultraBranch ho w Ω L U z)
    (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t) (hi : belongs i w) :
    ∃ s, belongs s t ∧ functionOn s i ∧ groundRestriction (hg.embed ho s) z (hg.embed ho i) := by
  obtain ⟨_,_,hu,_,_,hp,hr,ht⟩ := h
  obtain ⟨e,T,hT,u,hU,hue⟩ := hg.ultra_stem_reads hw hu.1 hp hr hi
  have hword := (hU.2 u hU.1).2.1
  obtain ⟨k,hk,hf⟩ := hword.1
  have hik := (show functionOn u k from ⟨_,hf⟩).domain hue
  obtain ⟨s,hs,hsg⟩ := groundFiniteSequence.restrict hf ((hw.member_ordinal hk).1 i hik) hi
  exact ⟨s,(ht s).mpr (hword.down hs hsg.2),hsg.1,hz.stem_restrict hT hU hsg⟩

/-- Pulling the values back one coordinate at a time does not assume that
the infinite sequence of values belongs to the ground. -/
structure ultraEvaluation (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (w C : M) (z V : hg.Extension ho.preorder) : Prop where
  fn : functionGraph V (hg.embed ho w) (hg.embed ho w)
  trace : ∀ x y, graphAt V x y → ∃ i s r, belongs i w ∧ functionOn s i ∧
    groundRestriction (hg.embed ho s) z (hg.embed ho i) ∧ graphAt C s r ∧
      x = hg.embed ho i ∧ y = hg.embed ho r

theorem ultraBranch.evaluate (hz : hg.ultraBranch ho w Ω L U z)
    (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    (hC : functionGraph C t w) : ∃ V, hg.ultraEvaluation ho w C z V := by
  let _ := hg.zfc ho
  have hon : functionOn z (hg.embed ho w) := ⟨_,hz.fn⟩
  let φ : Code 4 := exQ (groundRestrictionF 4 0 2 ⊓ graphAtF 1 4 3)
  have he (x y : hg.Extension ho.preorder) :
      φ.Realize default (Fin.snoc (Fin.snoc ![z,hg.embed ho C] x) y) ↔
        ∃ s, groundRestriction s z x ∧ graphAt (hg.embed ho C) s y := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_groundRestriction,realize_graphAt]
    rfl
  obtain ⟨V,hV,hv⟩ := ground_uniformize (hg.embed ho w) φ ![z,hg.embed ho C] (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho x w).mp hx
    obtain ⟨s,hs,_,hr⟩ := hz.segment hw h hi
    obtain ⟨a,_,ha,_⟩ := hC.2 s hs
    exact ⟨_,(he _ _).mpr ⟨_,hr,(hg.embed_graph ho C s a).mpr ha⟩⟩)
  simp only [he] at hv
  refine ⟨V,hV.bounded_by ?_,?_⟩
  · intro x y hxy
    obtain ⟨_,_,ha⟩ := hv x y hxy
    have hf := hg.embed_function ho hC
    exact hf.value ((show functionOn _ _ from ⟨_,hf⟩).domain ha) ha
  · intro x y hxy
    obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho x w).mp (hV.domain hxy)
    obtain ⟨s,hs,hsf,hr⟩ := hz.segment hw h hi
    obtain ⟨u,hu,hy⟩ := hv _ _ hxy
    obtain rfl := hu.unique hon hr
    obtain ⟨a,_,ha,_⟩ := hC.2 s hs
    have hC' : functionOn (hg.embed ho C) (hg.embed ho t) := ⟨_,hg.embed_function ho hC⟩
    exact ⟨i,s,a,hi,hsf,hr,ha,rfl,hC'.single hy ((hg.embed_graph ho C s a).mpr ha)⟩

theorem ultraEvaluation.at_node {V : hg.Extension ho.preorder} {r : M}
    (hv : hg.ultraEvaluation ho w C z V) (hz : functionOn z (hg.embed ho w))
    (hc : functionGraph C t w) (hi : belongs i w)
    (hs : groundRestriction (hg.embed ho s) z (hg.embed ho i)) (hr : graphAt C s r) :
    graphAt V (hg.embed ho i) (hg.embed ho r) := by
  let _ := hg.zfc ho
  obtain ⟨x,_,hx,_⟩ := hv.fn.2 _ ((hg.embed_mem ho i w).mpr hi)
  obtain ⟨j,u,a,_,_,hu,ha,eq,rfl⟩ := hv.trace _ x hx
  obtain rfl := hg.embed_injective ho eq
  obtain rfl := hg.embed_injective ho (hs.unique hz hu)
  obtain rfl := (show functionOn C t from ⟨_,hc⟩).single hr ha
  exact hx

end GroundGeneric
end Michael.Internal
