module

public import Michael.Model.GroundSumTagCuts
public import Michael.Forcing.GroundTailFactorSuccessor
public import Michael.Forcing.GroundFactorGeneric

/-! # The actual generic of an adjacent factor

The generic here is exactly the upward closure of the interpreted image
of the given filter, not an independently chosen generic. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π D E m A f : M} {G H : Set M}

theorem GroundCommonLift.generic (h : GroundCommonLift S L P R f)
    (hs : preorderOn S L) (hr : preorderOn P R) (hg : GroundGeneric S L H) :
    GroundGeneric P R {v | ∃ s ∈ H, ∃ u, graphAt f s u ∧ graphAt R u v} := by
  constructor
  · rintro v ⟨s,_,u,_,hu⟩
    exact (hr.2.1 _ _ hu).2
  · obtain ⟨s,hs⟩ := hg.nonempty
    obtain ⟨u,hu⟩ := h.domain s (hg.domain hs)
    exact ⟨u,s,hs,u,hu,hr.1 _ (h.value _ _ hu)⟩
  · rintro v w ⟨s,hs,u,hu,hv⟩ hvw
    exact ⟨s,hs,u,hu,hr.2.2 _ _ _ hv hvw⟩
  · rintro v w ⟨s,h₁,u,hu,hv⟩ ⟨t,h₂,z,hz,hw⟩
    obtain ⟨e,he,hes,het⟩ := hg.directed h₁ h₂
    obtain ⟨d,hd⟩ := h.domain e (hg.domain he)
    exact ⟨d,⟨e,he,d,hd,hr.1 _ (h.value _ _ hd)⟩,
      hr.2.2 _ _ _ (h.mono hd hu hes) hv,hr.2.2 _ _ _ (h.mono hd hz het) hw⟩
  · intro D hD
    obtain ⟨E,hE⟩ := ground_separate S (exQ (graphAtF 0 2 3 ⊓ belongsF 3 1)) ![f,D]
    have he (s : M) : belongs s E ↔ belongs s S ∧ ∃ u, graphAt f s u ∧ belongs u D := by
      simp only [hE,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_belongs]
      rfl
    have de : groundDense S L E := by
      refine ⟨fun s hs => ((he s).mp hs).1,?_⟩
      intro s hsS
      obtain ⟨u,hu⟩ := h.domain s hsS
      obtain ⟨d,hd,hdu⟩ := hD.2 u (h.value _ _ hu)
      obtain ⟨e,hes,_,hed⟩ := h.lift hu hu hdu hdu
      exact ⟨e,(he e).mpr ⟨(hs.2.1 _ _ hes).1,d,hed,hd⟩,hes⟩
    obtain ⟨e,h₁,h₂⟩ := hg.meet E de
    obtain ⟨_,d,hed,hd⟩ := (he e).mp h₂
    exact ⟨d,⟨e,h₁,d,hed,hr.1 _ (h.value _ _ hed)⟩,hd⟩

theorem groundTwoStep.generic_coordinate [Countable M]
    (h : groundTwoStep P R S L D E m π A)
    (ho : forcingOrder P R b) (hg : GroundGeneric P R G) (hH : GroundGeneric S L H)
    (hG : ∀ s ∈ H, ∀ p, graphAt π s p → p ∈ G) :
    ∃ J : Set (hg.Extension ho.preorder),
      GroundGeneric (hg.interpret ho.preorder ⟨D,h.order.1⟩)
        (hg.interpret ho.preorder ⟨E,h.order.2.1⟩) J ∧
      ∀ v, v ∈ J ↔ ∃ s ∈ H, ∃ z : GroundName P, graphAt A s z.val ∧
        graphAt (hg.interpret ho.preorder ⟨E,h.order.2.1⟩) (hg.interpret ho.preorder z) v := by
  let _ := hg.zfc ho
  obtain ⟨B,Y,g⟩ := h.projection.factor h.preorder hg ho
  obtain ⟨f,hf⟩ := ho.active_graph h.projection.graph h.graph h.name
  have hf' : groundActiveGraph ho π A f := hf
  have hl := h.common_lift g (F := f) hf'
  refine ⟨_,hl.generic g.preorder (h.order.interpreted ho hg).preorder (g.to_quotient hH hG),?_⟩
  intro v
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,x,hx,hxv⟩
    obtain ⟨_,z,hz,rfl⟩ := (hf'.at_label hg).mp hx
    exact ⟨s,hs,z,hz,hxv⟩
  · rintro ⟨s,hs,z,hz,hzv⟩
    obtain ⟨p,_,hsp,_⟩ := h.projection.graph.2 _ (hH.domain hs)
    exact ⟨_,⟨s,hs,rfl⟩,_,(hf'.at_label hg).mpr ⟨⟨p,hG s hs p hsp,hsp⟩,z,hz,rfl⟩,hzv⟩

end Michael.Internal
