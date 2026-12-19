module

public import Michael.Forcing.GroundRelativeLaverTable

/-!
# Relative Laver property for one evaluated fiber

The alphabet at i need only be finite after the prefix generic is fixed.
The width can also be a new function of that extension. No assumption
of a ground-model finite bound on all decisions in a row is imposed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {P R b S L π A Q Z m s B W w : M} {G : Set M}

/-- The active decisions in a given row are confined to a finite set
of the prefix extension. -/
def groundActiveFinite [M ⊨ ZFC.theory] (hg : GroundGeneric P R G)
    (ho : forcingOrder P R b) (π L s w B W : M) : Prop :=
  ∀ i, belongs i w → ∃ D, groundFinite D (hg.embed ho w) ∧
    ∀ d a y, graphAt π d a → a ∈ G → groundDecision L s B W i d y → belongs (hg.embed ho y) D

/-- The parameter F is the graph of the active labels in this extension. -/
def groundActiveSlalom (F L s B W Z w f v z Y : M) : Prop :=
  graphAt Z z v ∧ groundSlalom w f Y ∧
    ∀ i, belongs i w → ∀ d u y D, groundDecision L s B W i d y → graphAt F d u →
      graphAt Z u z → graphAt Y i D → belongs y D

def groundActiveSlalomF : Code 11 :=
  graphAtF 5 9 8 ⊓ (groundSlalomF 6 7 10 ⊓
    allQ (impQ (belongsF 11 6) (allQ (allQ (allQ (allQ
      (impQ (groundDecisionF 1 2 3 4 11 12 14) (impQ (graphAtF 0 12 13)
        (impQ (graphAtF 5 13 9) (impQ (graphAtF 10 11 15) (belongsF 14 15)))))))))))

theorem realize_groundActiveSlalom (a : Empty → M) (v : Fin 11 → M) :
    groundActiveSlalomF.Realize a v ↔
      groundActiveSlalom (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) := by
  simp only [groundActiveSlalomF,groundActiveSlalom,allQ,impQ,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_groundSlalom,realize_graphAt,
    realize_groundDecision,realize_belongs]
  rfl

variable [M ⊨ ZFC.theory]

/-- Old finite alphabets suffice, but are not required. -/
theorem groundFiniteRows.active (hr : groundFiniteRows L s w B W)
    (hg : GroundGeneric P R G) (ho : forcingOrder P R b) (π : M) :
    groundActiveFinite hg ho π L s w B W := by
  intro i hi
  obtain ⟨D,hD,_⟩ := ground_possibilities L s B W i
  exact ⟨_,hg.embed_finite ho (hr i hi D hD),fun d _ y _ _ hd =>
    (hg.embed_mem ho y D).mpr ((hD _).mpr ⟨d,hd⟩)⟩

namespace groundTwoStep

variable (h : groundTwoStep P R S L Q Z m π A)
variable {ho : forcingOrder P R b} {f : GroundName P}

theorem fiber_slalom (hf : groundActiveGraph ho π A f) (hg : GroundGeneric P R G)
    {v g : hg.Extension ho.preorder}
    (hv : graphAt (hg.interpret ho.preorder f) (hg.embed ho s) v)
    (ht : groundDecisionTable L s w B W)
    (hfin : groundActiveFinite hg ho π L s w B W)
    (hw : groundWidth (hg.embed ho w) g)
    (hl : groundLaver (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
      (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho w)) :
    ∃ z Y, groundActiveSlalom (hg.interpret ho.preorder f) (hg.embed ho L) (hg.embed ho s)
      (hg.embed ho B) (hg.embed ho W) (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩)
      (hg.embed ho w) g v z Y := by
  let _ := hg.zfc ho
  obtain ⟨T,hT,he⟩ := h.active_table hf hg hv ht
  have hsmall : groundFiniteRows (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) v
      (hg.embed ho w) (hg.embed ho B) T := by
    intro j hj D hD
    obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho j w).mp hj
    obtain ⟨E,hE,hsub⟩ := hfin i hi
    apply hE.of_subset
    intro y hy
    obtain ⟨u,hu⟩ := (hD y).mp hy
    obtain ⟨d,z,hd,hdu,rfl⟩ := (he i hi _ _).mp hu
    obtain ⟨⟨a,ha,hda⟩,_⟩ := (hf.at_label hg).mp hdu
    exact hsub d a z hda ha hd
  obtain ⟨z,Y,hz,hY,hy⟩ := hl.slalom (h.member hf hg _ _ hv) hT hsmall hw
  refine ⟨z,Y,hz,hY,?_⟩
  intro j hj d u y D hd hdu huz hD
  obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho j w).mp hj
  obtain ⟨c,_,_,_,rfl,_⟩ := (hf _ hg _ _).mp hdu
  obtain ⟨a,_,rfl⟩ := (hg.belongs_embed_iff ho y B).mp hd.2.1
  have h₁ := (hg.embed_decision ho L s B W i c a).mp hd
  have h₂ := (he i hi u _).mpr ⟨c,a,h₁,hdu,rfl⟩
  exact (hy _ _ hD _).mpr ⟨u,huz,h₂.2⟩

end groundTwoStep
end Michael.Internal
