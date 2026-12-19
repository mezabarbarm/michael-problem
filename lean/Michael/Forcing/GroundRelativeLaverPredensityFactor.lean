module

public import Michael.Forcing.GroundRelativeLaverPredensityPull
public import Michael.Forcing.GroundRelativeLaverPredensityPush

/-! # Tagged advancement passes to the actual quotient

The old request and old master condition are chosen on the same
small cone of the original order. Restoring the prescribed middle
prefix only requires a one-sided separative comparison.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π T K σ τ w E A D p q s r a d F J x y : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z B Y ρ U X : hg.Extension ho.preorder}

variable [Countable M]

theorem groundFactorHull.advance
    (h : groundFactorHull hg ho S E Q Z U) (h' : groundFactorHull hg ho T E B Y U)
    (f : GroundFactor hg ho π S L Q Z) (k : GroundFactor hg ho σ T K B Y)
    (j : GroundTailFactor hg ho τ B Y Q Z ρ)
    (ht : groundFactorTests R T K σ E) (ha : groundLocalAdvance S L T K τ E)
    (hlift : ∀ p, belongs (hg.embed ho p) Q → ∀ a ∈ G, ∃ q d, d ∈ G ∧
      graphAt π q d ∧ graphAt R d a ∧ graphAt L q p ∧
      ∀ u, graphAt Z u (hg.embed ho p) → groundCompatible Z u (hg.embed ho q))
    (hrestore : ∀ p q s, belongs (hg.embed ho p) Q → graphAt τ s q →
      (∀ u, graphAt Z u (hg.embed ho p) → groundCompatible Z u (hg.embed ho q)) →
      ∃ t, graphAt ρ t (hg.embed ho p) ∧ ∀ u, graphAt Y u t → groundCompatible Y u (hg.embed ho s)) :
    groundLocalAdvance Q Z B Y ρ U := by
  let _ := hg.zfc ho
  let _ : Countable (hg.Extension ho.preorder) := (hg.interpret_surjective ho.preorder).countable
  intro p hp hm X hf
  obtain ⟨p,_,_,_,rfl⟩ := (f.carrier _).mp hp
  obtain ⟨a,haG,hmaster⟩ := h.old_master f hp hm
  obtain ⟨F,c,hcG,hreq,hread⟩ := h'.old_request f k j hp hf
  obtain ⟨e,he,hea,hec⟩ := hg.directed haG hcG
  obtain ⟨q,d,_,hqd,hde,hqp,hdom⟩ := hlift p hp e he
  obtain ⟨s,hsq,hsm,hmeet⟩ := ha q (f.order.2.1 _ _ hqp).1
    (hmaster q d hqd (ho.2.2.1 _ _ _ hde hea) hqp)
    F (hreq q d hqd (ho.2.2.1 _ _ _ hde hec) hqp)
  obtain ⟨t,htp,hbelow⟩ := hrestore p q s hp hsq hdom
  refine ⟨t,htp,?_,?_⟩
  · intro D hdu hD r hrt
    obtain ⟨v,hvr,hvs⟩ := hbelow r hrt
    obtain ⟨y,hyu,hyd,z,hzv,hzy⟩ := h'.new_master k ht hsm D hdu hD v hvs
    exact ⟨y,hyu,hyd,z,k.preorder.2.2 _ _ _ hzv hvr,hzy⟩
  · intro r hrt
    obtain ⟨v,hvr,hvs⟩ := hbelow r hrt
    obtain ⟨I,hvi,hi⟩ := exists_groundGeneric k.preorder (k.preorder.2.1 _ _ hvr).1
    obtain ⟨H,hH,_,rfl⟩ := k.recover hi
    obtain ⟨s',hs',he'⟩ := hi.upward hvi hvs
    obtain rfl := hg.embed_injective ho he'
    obtain ⟨D,hD⟩ := ground_separate T
      (exQ (exQ (exQ (graphAtF 0 4 5 ⊓ (graphAtF 1 5 6 ⊓
        (graphAtF 2 6 7 ⊓ graphAtF 3 4 7)))))) ![τ,L,F,K]
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hD
    change ∀ z, belongs z D ↔ belongs z T ∧ ∃ a b x, graphAt τ z a ∧ graphAt L a b ∧
      graphAt F b x ∧ graphAt K z x at hD
    obtain ⟨z,hz,hzD⟩ := hH.local_meet k.order hs' D (by
      intro r _ hrs
      obtain ⟨z,a,b,x,hzr,hza,hab,hbx,hzx⟩ := hmeet r hrs
      exact ⟨z,hzr,(hD _).mpr ⟨(k.order.2.1 _ _ hzr).1,a,b,x,hza,hab,hbx,hzx⟩⟩)
    obtain ⟨_,a,b,x,hza,hab,hbx,hzx⟩ := (hD _).mp hzD
    have hzi : hg.embed ho z ∈ hg.embed ho '' H := ⟨z,hz,rfl⟩
    have hza' := (j.read _ _).mpr ⟨hi.domain hzi,(hg.embed_graph ho _ _ _).mpr hza⟩
    have haQ := j.projection.graph.value (hi.domain hzi) hza'
    have hab' := f.up haQ hab
    obtain ⟨l,hbl,hlx⟩ := hread b x (f.preorder.2.1 _ _ hab').2 hbx
    obtain ⟨w,_,hwv,hwz⟩ := hi.directed hvi hzi
    obtain ⟨u,_,hwu,_⟩ := j.projection.graph.2 _ (k.preorder.2.1 _ _ hwv).1
    exact ⟨_,u,_,_,k.preorder.2.2 _ _ _ hwv hvr,hwu,
      f.preorder.2.2 _ _ _ (j.projection.mono hwu hza' hwz) (f.preorder.2.2 _ _ _ hab' hbl),
      hlx,k.preorder.2.2 _ _ _ hwz (k.up (hi.domain hzi) hzx)⟩

end Michael.Internal
