module

public import Michael.Forcing.GroundFunctionDecisions
public import Michael.Forcing.GroundMasterCapture
public import Michael.Forcing.GroundRealCapture
public import Michael.Forcing.GroundImageCardinality

/-! # Capturing all values of an internally countable function -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t p q A B W w δ : M} {G : Set M}

theorem groundDecisionTable.strengthen (h : groundDecisionTable R p A B W)
    (ho : preorderOn P R) (hqp : graphAt R q p) : groundDecisionTable R q A B W := by
  intro x hx
  constructor
  · rintro r y s z ⟨hrq,hy,hr⟩ ⟨hsq,hz,hs⟩ hc
    exact (h x hx).1 r y s z ⟨ho.2.2 _ _ _ hrq hqp,hy,hr⟩
      ⟨ho.2.2 _ _ _ hsq hqp,hz,hs⟩ hc
  · intro r hrq
    obtain ⟨s,y,hsr,_,hy,hs⟩ := (h x hx).2 r (ho.2.2 _ _ _ hrq hqp)
    exact ⟨s,y,hsr,ho.2.2 _ _ _ hsr hrq,hy,hs⟩

theorem GroundGeneric.captured_table (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hm : groundMasterSupply P R w)
    (hp : p ∈ G) (ha : embeds A w) (hW : groundDecisionTable R p A B W) :
    ∃ q, q ∈ G ∧ graphAt R q p ∧ ∃ D, embeds D w ∧ groundCaptured R q A B W D := by
  let φ : Code 7 := graphAtF 0 6 1 ⊓ exQ (embedsF 7 2 ⊓ groundCapturedF 0 6 3 4 5 7)
  obtain ⟨S,hS⟩ := ground_separate P φ ![R,p,w,A,B,W]
  have hs (q : M) : belongs q S ↔ belongs q P ∧ graphAt R q p ∧
      ∃ D, embeds D w ∧ groundCaptured R q A B W D := by
    simp only [hS,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_embeds,realize_groundCaptured]
    rfl
  obtain ⟨q,hq,hqS⟩ := hg.local_meet ho.preorder hp S (by
    intro r hr hrp
    obtain ⟨q,D,hqr,hD,hcap⟩ := hm.capture ho.preorder hw hr ha (hW.strengthen ho.preorder hrp)
    exact ⟨q,hqr,(hs q).mpr ⟨(ho.2.1 _ _ hqr).1,ho.2.2.1 _ _ _ hqr hrp,D,hD,hcap⟩⟩)
  exact ⟨q,hq,((hs q).mp hqS).2⟩

variable [Countable M]

theorem GroundGeneric.function_capture_values (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hm : groundMasterSupply P R w)
    (ha : embeds A w) {f : hg.Extension ho.preorder}
    (hf : functionGraph f (hg.embed ho A) (hg.embed ho B)) :
    ∃ D, embeds D w ∧ ∀ x, belongs x A → ∀ y, belongs y B →
      graphAt f (hg.embed ho x) (hg.embed ho y) → belongs y D := by
  obtain ⟨a,rfl⟩ := hg.interpret_surjective ho.preorder f
  obtain ⟨p,hp,hpF⟩ := (hg.function_iff ho a A B).mp hf
  obtain ⟨W,hW,hWe⟩ := hpF.table
  obtain ⟨q,hq,_,D,hD,hcap⟩ := hg.captured_table ho hw hm hp ha hW
  refine ⟨D,hD,?_⟩
  intro x hx y hy hxy
  obtain ⟨r,hr,hrval⟩ := (hg.value_iff ho a x y).mp hxy
  obtain ⟨s,hs,hsq,hsr⟩ := hg.directed hq hr
  have hval : ho.decidesValue s a x y :=
    groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
      (v := ![a.val,(ho.check x).val,(ho.check y).val]) hrval ho.preorder hsr
  exact hcap x hx s y ⟨hsq,hy,(hWe s (hg.domain hs) x hx y hy).mpr hval⟩

theorem GroundGeneric.function_bounded (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hm : groundMasterSupply P R w)
    (hδ : groundCountableBounds w δ) {f : hg.Extension ho.preorder}
    (hf : functionGraph f (hg.embed ho w) (hg.embed ho δ)) :
    ∃ b, belongs b δ ∧ ∀ x y, graphAt f x y → belongs y (hg.embed ho b) := by
  let _ := hg.zfc ho
  obtain ⟨D,hD,hcap⟩ := hg.function_capture_values ho hw hm (embeds.refl w) hf
  obtain ⟨E,hE,_⟩ := ground_intersection_set D δ
  obtain ⟨b,hb,hEb⟩ := hδ E (fun y hy => ((hE y).mp hy).2)
    (hD.of_subset (fun y hy => ((hE y).mp hy).1))
  refine ⟨b,hb,?_⟩
  intro x y hxy
  have hx := (show functionOn f (hg.embed ho w) from ⟨hg.embed ho δ,hf⟩).domain hxy
  have hy := hf.value hx hxy
  obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x w).mp hx
  obtain ⟨y,hy0,rfl⟩ := (hg.belongs_embed_iff ho y δ).mp hy
  exact (hg.embed_mem ho y b).mpr (hEb y ((hE y).mpr ⟨hcap x hx0 y hy0 hxy,hy0⟩))

theorem GroundGeneric.countable_bounds (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hm : groundMasterSupply P R w)
    (hδ : groundCountableBounds w δ) :
    groundCountableBounds (hg.embed ho w) (hg.embed ho δ) := by
  let _ := hg.zfc ho
  intro A hA hAw
  classical
  by_cases hne : ∃ a, belongs a A
  · obtain ⟨f,hf⟩ := hAw.enumeration hne
    obtain ⟨b,hb,hbound⟩ := hg.function_bounded ho hw hm hδ (hf.1.widen hA)
    refine ⟨hg.embed ho b,(hg.embed_mem ho b δ).mpr hb,?_⟩
    intro y hy
    obtain ⟨x,_,hxy⟩ := hf.2 y hy
    exact hbound x y hxy
  · obtain ⟨e,_,he⟩ := hw.1.1
    obtain ⟨b,hb,_⟩ := hδ e (fun x hx => (he x hx).elim)
      (embeds.subset (fun x hx => (he x hx).elim))
    exact ⟨hg.embed ho b,(hg.embed_mem ho b δ).mpr hb,fun x hx => (hne ⟨x,hx⟩).elim⟩

end Michael.Internal
