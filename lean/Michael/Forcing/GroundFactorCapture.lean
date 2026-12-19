module

public import Michael.Forcing.GroundFactorLaver
public import Michael.Forcing.GroundRelativeLaverGeneric

/-!
# Actual slaloms in the chosen projected generic

We do not need Laver for every generic filter, nor any uniform
prefix-preserving choice of a name.  The new dense test belongs
to the specific intermediate extension. The function application
follows GroundRelativeLaverGeneric with this local hypothesis.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}


variable {w B W : M}

def GroundGeneric.hasFactorLaver (hG : GroundGeneric P R G)
    (hO : forcingOrder P R b) (π S L w : M) : Prop :=
  ∃ Q Z, GroundFactor hG hO π S L Q Z ∧ groundLaver Q Z (hG.embed hO w)

theorem GroundFactor.generic_slalom (f : GroundFactor hg ho π S L Q Z)
    (hH : GroundGeneric S L H) (hG : ∀ s ∈ H, ∀ p, graphAt π s p → p ∈ G)
    (hs : s ∈ H) (ht : groundDecisionTable L s w B W)
    (g : hg.Extension ho.preorder)
    (hfin : groundActiveFinite hg ho π L s w B W)
    (hw : groundWidth (hg.embed ho w) g)
    (hl : groundLaver Q Z (hg.embed ho w)) :
    ∃ r ∈ H, graphAt L r s ∧ ∃ Y, groundSlalom (hg.embed ho w) g Y ∧
      ∀ i, belongs i w → ∀ d a y, graphAt π d a → a ∈ G →
        groundDecision L r B W i d y → ∀ D, graphAt Y (hg.embed ho i) D → belongs (hg.embed ho y) D := by
  let _ := hg.zfc ho
  have hJ := f.to_quotient hH hG
  obtain ⟨D,hD⟩ := ground_separate Q (graphAtF 0 6 1 ⊓ groundThinRowsF 0 6 2 3 4 5)
    ![Z,hg.embed ho s,hg.embed ho w,hg.embed ho B,hg.embed ho W,g]
  simp only [BoundedFormula.realize_inf,realize_graphAt,realize_groundThinRows] at hD
  change ∀ q, belongs q D ↔ belongs q Q ∧ graphAt Z q (hg.embed ho s) ∧
    groundThinRows Z q (hg.embed ho w) (hg.embed ho B) (hg.embed ho W) g at hD
  obtain ⟨_,⟨r,hr,rfl⟩,hrD⟩ := hJ.local_meet f.preorder
    (show hg.embed ho s ∈ hg.embed ho '' H from ⟨s,hs,rfl⟩) D (by
      intro u hu hus
      obtain ⟨q,hqu,hq⟩ := hl u hu _ _ ((f.table ht).strengthen f.preorder hus) (by
        intro i hi A hA
        obtain ⟨E,hE,_⟩ := ground_possibilities Z (hg.embed ho s) (hg.embed ho B) (hg.embed ho W) i
        exact ((f.finite_iff.mpr hfin) i hi E hE).of_subset (hA.mono f.preorder hus hE)) g hw
      exact ⟨q,hqu,(hD q).mpr ⟨(f.preorder.2.1 _ _ hqu).1,f.preorder.2.2 _ _ _ hqu hus,hq⟩⟩)
  obtain ⟨_,hrs,hthin⟩ := (hD _).mp hrD
  obtain ⟨Y,hY,hrows⟩ := hthin.slalom
  refine ⟨r,hr,f.down hrs,Y,hY,?_⟩
  intro i _ d a y hda ha hd D hD'
  exact (hrows _ _ hD' _).mpr ⟨_,f.decision_iff.mpr ⟨f.active.mpr ⟨a,ha,hda⟩,hd⟩⟩

variable [Countable M]

/-- A name for a function in the longer model, with alphabet bounds
visible at the prefix, has its actual values captured in that prefix. -/
theorem GroundGeneric.factor_laver_function
    (hh : GroundGeneric S L H) (hc : forcingOrder S L c)
    (hπ : GroundProjection π S L P R)
    (h : (hh.project hc.preorder hπ).hasFactorLaver ho π S L w)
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
  obtain ⟨Q',Z',hfactor,hLav⟩ := h
  obtain ⟨r,hr,_,Y,hY,hcap⟩ := hfactor.generic_slalom hh (fun s hs p hsp => ⟨s,hs,hsp⟩) hs ht g (by
    intro i hi
    obtain ⟨E,hE,hcov⟩ := hfin i hi
    refine ⟨E,hE,?_⟩
    rintro d a y hda ha ⟨hds,hy,hdy⟩
    exact hcov d a y hda ha hds hy ((he d (hc.2.1 _ _ hds).1 i hi y hy).mp hdy)) hw hLav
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

