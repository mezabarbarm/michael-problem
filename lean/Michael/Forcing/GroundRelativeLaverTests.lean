module

public import Michael.Forcing.GroundRelativeLaverProjection

/-! # Two first-order tests of the active decisions in a prefix extension -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R b S L π B W w s r : M} {G : Set M}

def groundProjectedRow (π L B W U r i D : M) : Prop :=
  ∀ d a y, graphAt π d a → belongs a U → groundDecision L r B W i d y → belongs y D

def groundProjectedRowF (π L B W U r i D : Fin n) : Code n :=
  let x := fun k : Fin n => k.castSucc.castSucc.castSucc
  let d := (Fin.last n).castSucc.castSucc
  let a := (Fin.last (n+1)).castSucc
  let y := Fin.last (n+2)
  allQ (allQ (allQ (impQ (graphAtF (x π) d a) (impQ (belongsF a (x U))
    (impQ (groundDecisionF (x L) (x r) (x B) (x W) (x i) d y) (belongsF y (x D)))))))

theorem realize_groundProjectedRow (π L B W U r i D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundProjectedRowF π L B W U r i D).Realize a v ↔
      groundProjectedRow (v π) (v L) (v B) (v W) (v U) (v r) (v i) (v D) := by
  simp only [groundProjectedRowF,groundProjectedRow,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_graphAt,realize_groundDecision,realize_belongs,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundProjectedFiniteF : Code 8 :=
  groundWidthF 2 6 ⊓ allQ (impQ (belongsF 8 2)
    (exQ (groundFiniteF 9 2 ⊓ groundProjectedRowF 0 1 3 4 5 7 8 9)))

def groundProjectedCoverF : Code 8 :=
  exQ (groundSlalomF 2 6 8 ⊓ allQ (impQ (belongsF 9 2)
    (allQ (impQ (graphAtF 8 9 10) (groundProjectedRowF 0 1 3 4 5 7 9 10)))))

variable [M ⊨ ZFC.theory]

noncomputable def forcingOrder.projectionArgs (ho : forcingOrder P R b) (π L w B W : M) (U g : GroundName P) :
    Fin 7 → GroundName P := ![ho.check π,ho.check L,ho.check w,ho.check B,ho.check W,U,g]

theorem groundActiveFinite.strengthen {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
    (h : groundActiveFinite hg ho π L s w B W) (hl : preorderOn S L) (hrs : graphAt L r s) :
    groundActiveFinite hg ho π L r w B W := by
  intro i hi
  obtain ⟨D,hD,he⟩ := h i hi
  exact ⟨D,hD,fun d a y hda ha hd =>
    he d a y hda ha ⟨hl.2.2 _ _ _ hd.1 hrs,hd.2⟩⟩

namespace GroundGeneric
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
variable {U : GroundName P}

theorem projected_row_iff
    (hu : ∀ a, belongs (hg.embed ho a) (hg.interpret ho.preorder U) ↔ a ∈ G)
    (π L B W r i : M) (D : hg.Extension ho.preorder) :
    groundProjectedRow (hg.embed ho π) (hg.embed ho L) (hg.embed ho B)
      (hg.embed ho W) (hg.interpret ho.preorder U) (hg.embed ho r) (hg.embed ho i) D ↔
    ∀ d a y, graphAt π d a → a ∈ G → groundDecision L r B W i d y → belongs (hg.embed ho y) D := by
  constructor
  · exact fun h d a y hda ha hd =>
      h _ _ _ ((hg.embed_graph ho π d a).mpr hda) ((hu a).mpr ha)
        ((hg.embed_decision ho L r B W i d y).mpr hd)
  · intro h d a y hda ha hd
    obtain ⟨d,a,hda',rfl,rfl⟩ := (hg.graph_embed_iff ho π d a).mp hda
    obtain ⟨y,_,rfl⟩ := (hg.belongs_embed_iff ho y B).mp hd.2.1
    exact h d a y hda' ((hu a).mp ha) ((hg.embed_decision ho L r B W i d y).mp hd)

theorem projected_finite_iff
    (hu : ∀ a, belongs (hg.embed ho a) (hg.interpret ho.preorder U) ↔ a ∈ G)
    (π L w B W r : M) (g : GroundName P) :
    groundProjectedFiniteF.Realize default (Fin.snoc
      (hg.interpret ho.preorder ∘ ho.projectionArgs π L w B W U g) (hg.embed ho r)) ↔
      groundActiveFinite hg ho π L r w B W ∧
        groundWidth (hg.embed ho w) (hg.interpret ho.preorder g) := by
  simp only [groundProjectedFiniteF,allQ,exQ,impQ,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    realize_groundProjectedRow,realize_groundWidth,realize_groundFinite,realize_belongs]
  rw [and_comm]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h i hi
    obtain ⟨D,hD,he⟩ := h _ ((hg.embed_mem ho i w).mpr hi)
    exact ⟨D,hD,(hg.projected_row_iff ho hu π L B W r i D).mp he⟩
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho j w).mp hj
    obtain ⟨D,hD,he⟩ := h i hi
    exact ⟨D,hD,(hg.projected_row_iff ho hu π L B W r i D).mpr he⟩

theorem projected_cover_iff
    (hu : ∀ a, belongs (hg.embed ho a) (hg.interpret ho.preorder U) ↔ a ∈ G)
    (π L w B W r : M) (g : GroundName P) :
    groundProjectedCoverF.Realize default (Fin.snoc
      (hg.interpret ho.preorder ∘ ho.projectionArgs π L w B W U g) (hg.embed ho r)) ↔
      ∃ Y, groundSlalom (hg.embed ho w) (hg.interpret ho.preorder g) Y ∧
        ∀ i, belongs i w → ∀ d a y, graphAt π d a → a ∈ G → groundDecision L r B W i d y →
          ∀ D, graphAt Y (hg.embed ho i) D → belongs (hg.embed ho y) D := by
  simp only [groundProjectedCoverF,allQ,exQ,impQ,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    realize_groundProjectedRow,realize_groundSlalom,realize_graphAt,realize_belongs]
  refine exists_congr fun Y => and_congr_right fun _ => ?_
  constructor
  · intro h i hi d a y hda ha hd D hD
    exact (hg.projected_row_iff ho hu π L B W r i D).mp
      (h _ ((hg.embed_mem ho i w).mpr hi) D hD) d a y hda ha hd
  · intro h j hj D hD
    obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho j w).mp hj
    exact (hg.projected_row_iff ho hu π L B W r i D).mpr
      (fun d a y hda ha hd => h i hi d a y hda ha hd D hD)

end GroundGeneric
end Michael.Internal
