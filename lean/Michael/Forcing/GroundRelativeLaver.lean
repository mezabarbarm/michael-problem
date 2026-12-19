module

public import Michael.Forcing.GroundRelativeLaverFiber

/-!
# A prefix-preserving successor theorem for the relative Laver property

The strengthened condition and the slalom *name* are chosen in the old
model, simultaneously for all generics through the specified prefix.
The countability hypothesis is external, for the semantic forcing theorem.
The numbers, row sets and width estimates are internal to the models.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m s p B W w : M}

/-- Every active decision in the refinement is covered, not just the
decision selected by a particular generic for the longer order. -/
def groundRelativeLaver (ho : forcingOrder P R b) (L π w : M) : Prop :=
  ∀ s p, graphAt π s p → ∀ B W, groundDecisionTable L s w B W →
    ∀ g : GroundName P, (∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      groundActiveFinite hg ho π L s w B W ∧
      groundWidth (hg.embed ho w) (hg.interpret ho.preorder g)) →
      ∃ r, graphAt L r s ∧ graphAt π r p ∧
        ∃ Y : GroundName P, ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
          groundSlalom (hg.embed ho w) (hg.interpret ho.preorder g) (hg.interpret ho.preorder Y) ∧
            ∀ i, belongs i w → ∀ d a y, graphAt π d a → a ∈ G → groundDecision L r B W i d y →
              ∀ D, graphAt (hg.interpret ho.preorder Y) (hg.embed ho i) D →
                 belongs (hg.embed ho y) D

namespace groundTwoStep

variable [Countable M]
variable (h : groundTwoStep P R S L Q Z m π A)
variable {ho : forcingOrder P R b} {f : GroundName P}

theorem slalom_names (hf : groundActiveGraph ho π A f)
    (hs : graphAt π s p) {v : GroundName P} (hv : graphAt A s v.val)
    (ht : groundDecisionTable L s w B W) (g : GroundName P)
    (hb : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      groundActiveFinite hg ho π L s w B W ∧
      groundWidth (hg.embed ho w) (hg.interpret ho.preorder g))
    (hl : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      groundLaver (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho w)) :
    ∃ z Y : GroundName P, ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      groundActiveSlalom (hg.interpret ho.preorder f) (hg.embed ho L) (hg.embed ho s)
        (hg.embed ho B) (hg.embed ho W) (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩)
        (hg.embed ho w) (hg.interpret ho.preorder g) (hg.interpret ho.preorder v)
        (hg.interpret ho.preorder z) (hg.interpret ho.preorder Y) := by
  have hsS := h.graph.domain hv
  have hp := h.projection.graph.value hsS hs
  let a : Fin 9 → GroundName P := ![f,ho.check L,ho.check s,ho.check B,ho.check W,
    ⟨Z,h.order.2.1⟩,ho.check w,g,v]
  obtain ⟨z,hz⟩ := groundMaximum_generics ho.preorder hp (exQ groundActiveSlalomF) a (by
    intro G hg hpg
    have hv' := (hf.at_label (s := s) (v := hg.interpret ho.preorder v) hg).mpr
      ⟨⟨p,hpg,hs⟩,v,hv,rfl⟩
    obtain ⟨hfin,hw⟩ := hb G hg hpg
    simp only [exQ,BoundedFormula.realize_ex,realize_groundActiveSlalom]
    exact h.fiber_slalom hf hg hv' ht hfin hw (hl G hg hpg))
  obtain ⟨Y,hY⟩ := groundMaximum_generics ho.preorder hp groundActiveSlalomF (Fin.snoc a z) (by
    intro G hg hpg
    rw [Fin.comp_snoc]
    exact BoundedFormula.realize_ex.mp (hz G hg hpg))
  refine ⟨z,Y,fun G hg hpg => ?_⟩
  have hy := hY G hg hpg
  rw [Fin.comp_snoc,realize_groundActiveSlalom] at hy
  exact hy

theorem relative_laver (ho : forcingOrder P R b)
    (hl : ∀ (G : Set M) (hg : GroundGeneric P R G),
      groundLaver (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho w)) :
    groundRelativeLaver ho L π w := by
  obtain ⟨f,hf⟩ := ho.active_graph h.projection.graph h.graph h.name
  have hact : groundActiveGraph ho π A f := hf
  intro s p hs B W ht g hb
  have hsS := (show functionOn π S from ⟨P,h.projection.graph⟩).domain hs
  have hp := h.projection.graph.value hsS hs
  obtain ⟨y,hy,_⟩ := h.graph.entry hsS
  let v : GroundName P := ⟨y,h.name _ _ hy⟩
  obtain ⟨z,Y,hY⟩ := h.slalom_names hact hs (v := v) hy ht g hb (fun G hg _ => hl G hg)
  have hm : groundForceMem P R p z.val Q := by
    let u : Fin 2 → GroundName P := ![z,⟨Q,h.order.1⟩]
    have he := (groundForces_iff_generics ho.preorder hp (belongsF (0 : Fin 2) 1) u).mpr (by
      intro G hg hpg
      exact (realize_belongs _ _ _ _).mpr
        (((h.order.interpreted ho hg).2.1 _ _ (hY G hg hpg).1).1))
    exact he
  have hle : groundForcedGraph P R p Z z.val v.val := by
    let u : Fin 3 → GroundName P := ![⟨Z,h.order.2.1⟩,z,v]
    have he := (groundForces_iff_generics ho.preorder hp (graphAtF (0 : Fin 3) 1 2) u).mpr (by
      intro G hg hpg
      exact (realize_graphAt _ _ _ _ _).mpr (hY G hg hpg).1)
    have hu : Subtype.val ∘ u = ![Z,z.val,v.val] := by funext i; fin_cases i <;> rfl
    rw [hu] at he
    exact he
  obtain ⟨r,x,hr,hx,he⟩ := h.append _ _ hm
  have hrs := h.refine ho.preorder hr hx hy hs (ho.1 p hp) he z.property hle
  refine ⟨r,hrs,hr,Y,fun G hg hpg => ⟨(hY G hg hpg).2.1,?_⟩⟩
  intro i hi d a j hda ha hd D hD
  have hrz := (hact.at_label (s := r) (v := hg.interpret ho.preorder z) hg).mpr
    ⟨⟨p,hpg,hr⟩,⟨x,h.name _ _ hx⟩,hx,((hg.interpret_eq ho.preorder _ z).mpr ⟨p,hpg,he⟩).symm⟩
  obtain ⟨k,hk,_⟩ := h.graph.entry (h.preorder.2.1 _ _ hd.1).1
  let u : GroundName P := ⟨k,h.name _ _ hk⟩
  have hdu := (hact.at_label (s := d) (v := hg.interpret ho.preorder u) hg).mpr
    ⟨⟨a,ha,hda⟩,u,hk,rfl⟩
  have hds : groundDecision L s B W i d j := ⟨h.preorder.2.2 _ _ _ hd.1 hrs,hd.2⟩
  exact (hY G hg hpg).2.2 _ ((hg.embed_mem ho i w).mpr hi) _ _ _ _
    ((hg.embed_decision ho L s B W i d j).mpr hds) hdu (h.compare_active hact hg hd.1 hdu hrz) hD

end groundTwoStep
end Michael.Internal
