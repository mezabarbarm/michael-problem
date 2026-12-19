module

public import Michael.Forcing.GroundTwoStepImage
public import Michael.Forcing.GroundMasterCapture
public import Michael.Forcing.GroundLaver
public import Michael.Forcing.GroundFiniteSubsetsPreservation

/-!
# Decision tables in the quotient at a successor

For an active successor condition s, move all decisions below s to the
interpreted iterand. The table in the prefix extension has *exactly* the
active decisions. The generic for the prefix is arbitrary; no external
counting or well-foundedness of the underlying model is needed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m s B W w : M} {G : Set M}

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : forcingOrder P R b)

theorem embed_atomLookup (W d i y : M) :
    atomLookup (hg.embed ho W) (hg.embed ho d) (hg.embed ho i) (hg.embed ho y) ↔
      atomLookup W d i y := by
  let _ := hg.zfc ho
  constructor
  · rintro ⟨z,hz,hzW⟩
    obtain ⟨a,ha⟩ := pairCode_exists i y
    obtain rfl := hz.unique ((hg.embed_pair ho a i y).mpr ha)
    exact ⟨a,ha,(hg.embed_graph ho W d a).mp hzW⟩
  · rintro ⟨z,hz,hzW⟩
    exact ⟨_,(hg.embed_pair ho z i y).mpr hz,(hg.embed_graph ho W d z).mpr hzW⟩

theorem embed_decision (L s B W i d y : M) :
    groundDecision (hg.embed ho L) (hg.embed ho s) (hg.embed ho B) (hg.embed ho W)
      (hg.embed ho i) (hg.embed ho d) (hg.embed ho y) ↔ groundDecision L s B W i d y := by
  rw [groundDecision, hg.embed_graph, hg.embed_mem, hg.embed_atomLookup]
  rfl

end GroundGeneric

namespace groundTwoStep

variable (h : groundTwoStep P R S L Q Z m π A)
variable {ho : forcingOrder P R b} {f : GroundName P}

/-- Restrict a table of the longer order to the active conditions and
push it along their evaluated last-coordinate map. -/
theorem active_table (hf : groundActiveGraph ho π A f) (hg : GroundGeneric P R G)
    {v : hg.Extension ho.preorder}
    (hv : graphAt (hg.interpret ho.preorder f) (hg.embed ho s) v)
    (ht : groundDecisionTable L s w B W) :
    ∃ T, groundDecisionTable (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) v
        (hg.embed ho w) (hg.embed ho B) T ∧
      ∀ i, belongs i w → ∀ u y,
        (groundDecision (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) v
          (hg.embed ho B) T (hg.embed ho i) u y ↔
        ∃ d z : M, groundDecision L s B W i d z ∧
          graphAt (hg.interpret ho.preorder f) (hg.embed ho d) u ∧ y = hg.embed ho z) := by
  let _ := hg.zfc ho
  let q := hg.interpret ho.preorder ⟨Q,h.order.1⟩
  let r := hg.interpret ho.preorder ⟨Z,h.order.2.1⟩
  let F := hg.interpret ho.preorder f
  have hr := h.order.interpreted ho hg
  obtain ⟨U,hU⟩ := ground_union₂ (hg.embed ho w) (hg.embed ho B)
  obtain ⟨T,hT⟩ := ground_table (n := 5) q U
    (exQ (graphAtF 0 8 5 ⊓ groundDecisionF 1 2 3 4 6 8 7))
    ![F,hg.embed ho L,hg.embed ho s,hg.embed ho B,hg.embed ho W]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundDecision] at hT
  have he (i : M) (hi : belongs i w) (u y : hg.Extension ho.preorder) :
      groundDecision r v (hg.embed ho B) T (hg.embed ho i) u y ↔
        ∃ d z : M, groundDecision L s B W i d z ∧
          graphAt F (hg.embed ho d) u ∧ y = hg.embed ho z := by
    have hiU := (hU _).mpr (.inl ((hg.embed_mem ho i w).mpr hi))
    constructor
    · rintro ⟨hu,hy,e⟩
      obtain ⟨z,hz,rfl⟩ := (hg.belongs_embed_iff ho y B).mp hy
      obtain ⟨x,hx,hd⟩ := (hT _ (hr.2.1 _ _ hu).1 _ hiU _ ((hU _).mpr (.inr hy))).mp e
      obtain ⟨d,_,_,_,rfl,_⟩ := (hf G hg _ _).mp hx
      exact ⟨d,z,(hg.embed_decision ho L s B W i d z).mp hd,hx,rfl⟩
    · rintro ⟨d,z,hd,hdu,rfl⟩
      have hy := (hg.embed_mem ho z B).mpr hd.2.1
      exact ⟨h.compare_active hf hg hd.1 hdu hv,hy,
        (hT _ (h.member hf hg _ _ hdu) _ hiU _ ((hU _).mpr (.inr hy))).mpr
          ⟨_,hdu,(hg.embed_decision ho L s B W i d z).mpr hd⟩⟩
  refine ⟨T,?_,he⟩
  intro i hmem
  obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hmem
  constructor
  · intro u y u' y' h₁ h₂ hc
    obtain ⟨d,z,hd,hdu,rfl⟩ := (he i hi _ _).mp h₁
    obtain ⟨d',z',hd',hdu',rfl⟩ := (he i hi _ _).mp h₂
    exact congrArg _ ((ht i hi).1 _ _ _ _ hd hd' (h.compatible hf hg hdu hdu' hc))
  · intro u hu
    obtain ⟨D,hD,_⟩ := ground_decision_test S L s B W i
    obtain ⟨E,hE,_⟩ := ground_fiber_image (h.member hf hg) (hg.embed ho D)
    have hde := h.dense_image hf hg (hD.dense h.preorder (ht i hi)) hE
    obtain ⟨u',hu',hu'u⟩ := hde.2 u (hr.2.1 _ _ hu).1
    obtain ⟨x,hx,hxu⟩ := (hE _).mp hu'
    obtain ⟨d,hd,rfl⟩ := (hg.belongs_embed_iff ho x D).mp hx
    have hc := h.compatible hf hg hxu hv
      ⟨u',hr.1 _ (hde.1 _ hu'),hr.2.2.1 _ _ _ hu'u hu⟩
    obtain ⟨z,hz⟩ := ((hD d).mp hd).2.resolve_left (fun e => e hc)
    exact ⟨u',_,hu'u,(he i hi _ _).mpr ⟨d,z,hz,hxu,rfl⟩⟩

end groundTwoStep
end Michael.Internal
