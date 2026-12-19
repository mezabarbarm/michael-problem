module

public import Michael.Forcing.GroundRelativeLaverTests

/-!
# Actual capture in a longer generic

It suffices that the active alphabets be finite in the *one* prefix
extension under consideration. The truth lemma and a definable dense
set turn the relative theorem into actual capture in that extension.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R b S L c π s w B W : M} {H : Set M}

theorem groundRelativeLaver.generic {ho : forcingOrder P R b}
    (h : groundRelativeLaver ho L π w) (hπ : GroundProjection π S L P R)
    (hl : preorderOn S L) (hh : GroundGeneric S L H) (hs : s ∈ H)
    (ht : groundDecisionTable L s w B W)
    (g : (hh.project hl hπ).Extension ho.preorder)
    (hfin : groundActiveFinite (hh.project hl hπ) ho π L s w B W)
    (hw : groundWidth ((hh.project hl hπ).embed ho w) g) :
    let hg := hh.project hl hπ
    ∃ r ∈ H, graphAt L r s ∧ ∃ Y, groundSlalom (hg.embed ho w) g Y ∧
      ∀ i, belongs i w → ∀ d a y, graphAt π d a → a ∈ {a | ∃ d ∈ H, graphAt π d a} →
        groundDecision L r B W i d y → ∀ D, graphAt Y (hg.embed ho i) D → belongs (hg.embed ho y) D := by
  let hg := hh.project hl hπ
  obtain ⟨g,rfl⟩ := hg.interpret_surjective ho.preorder g
  obtain ⟨U,hU⟩ := ho.filter_name
  let v := ho.projectionArgs π L w B W U g
  have htst := (hg.projected_finite_iff ho (hU _ hg) π L w B W s g).mpr ⟨hfin,hw⟩
  obtain ⟨a,⟨d,hd,hda⟩,ha⟩ := (hg.truth ho.preorder groundProjectedFiniteF
    (Fin.snoc v (ho.check s))).mp (by rw [Fin.comp_snoc]; exact htst)
  obtain ⟨t,htH,hts,htd⟩ := hh.directed hs hd
  obtain ⟨r,hr,hrt,he⟩ := hπ.meet_formula ho hl hh htH groundProjectedCoverF v (by
    intro q hq hqt
    obtain ⟨p,_,hqp,_⟩ := hπ.graph.2 q hq
    have hpa := hπ.mono hqp hda (hl.2.2 _ _ _ hqt htd)
    have hqs := hl.2.2 _ _ _ hqt hts
    obtain ⟨r,hrq,hrp,Y,hY⟩ := h q p hqp B W (ht.strengthen hl hqs) g (by
      intro G hG hpg
      have hforced := (hG.truth ho.preorder groundProjectedFiniteF (Fin.snoc v (ho.check s))).mpr
        ⟨a,hG.upward hpg hpa,ha⟩
      rw [Fin.comp_snoc] at hforced
      obtain ⟨hF,hW⟩ := (hG.projected_finite_iff ho (hU _ hG) π L w B W s g).mp hforced
      exact ⟨hF.strengthen hl hqs,hW⟩)
    refine ⟨r,p,hrq,hrp,fun G hG hpg => ?_⟩
    exact (hG.projected_cover_iff ho (hU _ hG) π L w B W r g).mpr ⟨_,hY G hG hpg⟩)
  exact ⟨r,hr,hl.2.2 _ _ _ hrt hts,(hg.projected_cover_iff ho (hU _ hg) π L w B W r g).mp he⟩

/-- A name for a function in the longer model, with alphabet bounds
visible at the prefix, has its actual values captured in that prefix. -/
theorem GroundGeneric.relative_laver_function {ho : forcingOrder P R b}
    (hh : GroundGeneric S L H) (hc : forcingOrder S L c)
    (h : groundRelativeLaver ho L π w) (hπ : GroundProjection π S L P R)
    (hs : s ∈ H) {f : GroundName S} (hf : hc.forcesFunction s f w B)
    (g : (hh.project hc.preorder hπ).Extension ho.preorder)
    (hw : groundWidth ((hh.project hc.preorder hπ).embed ho w) g)
    (hfin : let hg := hh.project hc.preorder hπ
      ∀ i, belongs i w → ∃ E, groundFinite E (hg.embed ho w) ∧
        ∀ d a y, graphAt π d a → a ∈ {a | ∃ t ∈ H, graphAt π t a} →
          graphAt L d s → belongs y B → hc.decidesValue d f i y → belongs (hg.embed ho y) E) :
    let hg := hh.project hc.preorder hπ
    ∃ Y, groundSlalom (hg.embed ho w) g Y ∧
      ∀ i y, graphAt (hh.interpret hc.preorder f) (hh.embed hc i) (hh.embed hc y) →
        ∀ D, graphAt Y (hg.embed ho i) D → belongs (hg.embed ho y) D := by
  let _ := hh.zfc hc
  obtain ⟨W,ht,he⟩ := hf.table
  obtain ⟨r,hr,_,Y,hY,hcap⟩ := h.generic hπ hc.preorder hh hs ht g (by
    intro i hi
    obtain ⟨E,hE,hcov⟩ := hfin i hi
    refine ⟨E,hE,?_⟩
    rintro d a y hda ha ⟨hds,hy,hdy⟩
    exact hcov d a y hda ha hds hy ((he d (hc.2.1 _ _ hds).1 i hi y hy).mp hdy)) hw
  refine ⟨Y,hY,?_⟩
  intro i y hiy D hD
  have ht' := (hh.function_iff hc f w B).mpr ⟨s,hs,hf⟩
  have hi := (show functionOn _ _ from ⟨_,ht'⟩).domain hiy
  have hy := (hh.embed_mem hc y B).mp (ht'.value hi hiy)
  have hi' := (hh.embed_mem hc i w).mp hi
  obtain ⟨u,hu,hu'⟩ := (hh.value_iff hc f i y).mp hiy
  obtain ⟨d,hd,hdr,hdu⟩ := hh.directed hr hu
  obtain ⟨a,_,hda,_⟩ := hπ.graph.2 d (hh.domain hd)
  have hval : hc.decidesValue d f i y :=
    groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
      (v := ![f.val,(hc.check i).val,(hc.check y).val]) hu' hc.preorder hdu
  exact hcap i hi' d a y hda ⟨d,hd,hda⟩
    ⟨hdr,hy,(he d (hh.domain hd) i hi' y hy).mpr hval⟩ D hD

end Michael.Internal
