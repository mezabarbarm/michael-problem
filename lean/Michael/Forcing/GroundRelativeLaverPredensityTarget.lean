module

public import Michael.Forcing.GroundRelativeLaverLimitAdvance

/-!
# One-step master extensions for a name not in the hull

The name N itself need not be in U, nor must there be a single old
member of U choosing all outcomes. Its *values* are old labels in U,
active in the respective prefix generics. Choose the master over each
singleton and use the maximum principle at p, not below a refinement.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

theorem groundClosedSets.label_singletons (hw : omegaSet w) (B : M) :
    groundClosedSets w B (fun U => ∀ x, belongs x U → ∀ D, belongs D B →
      singletonSet D x → belongs D U) := by
  have h := groundClosedSets.binary hw B (singletonSetF 2 0) (default : Fin 0 → M)
    (fun x _ D => singletonSet D x) (fun _ _ _ => realize_singletonSet _ _ _ _)
    (fun _ _ _ _ e e' => extensionality fun y => (e y).trans (e' y).symm)
  exact h.imp (fun _ _ _ h x hx => h x hx x hx)

variable [Countable M]
namespace groundTwoStep
variable (h : groundTwoStep P R S L Q Z m π A)
variable {ho : forcingOrder P R b} {f : GroundName P}

theorem named_target (hf : groundActiveGraph ho π A f)
    (hsB : isSubset S B)
    (hsing : ∀ x, belongs x S → belongs x U → ∃ D, belongs D U ∧ singletonSet D x)
    (hp : belongs p P) (N : GroundName P)
    (hn : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      ∃ x, belongs x U ∧ belongs x S ∧ hg.interpret ho.preorder N = hg.embed ho x ∧
        ∃ a ∈ G, graphAt π x a)
    (hc : ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      groundFiberClosed (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩)
        (hg.embed ho B) (hg.interpret ho.preorder f) (hg.embed ho U)) :
    ∃ s, graphAt π s p ∧ ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      ∃ u, graphAt (hg.interpret ho.preorder f) (hg.embed ho s) u ∧
        (∃ v, graphAt (hg.interpret ho.preorder f) (hg.interpret ho.preorder N) v ∧
          graphAt (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) u v) ∧
        groundFiberMaster (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
          (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho B)
          (hg.interpret ho.preorder f) (hg.embed ho U) u := by
  let φ : Code 7 := exQ (graphAtF 3 5 7 ⊓ graphAtF 1 6 7) ⊓
    groundFiberMasterF 0 1 2 3 4 6
  let v : Fin 6 → GroundName P :=
    ![⟨Q,h.order.1⟩,⟨Z,h.order.2.1⟩,ho.check B,f,ho.check U,N]
  obtain ⟨z,hz⟩ := groundMaximum_generics ho.preorder hp φ v (by
    intro G hg hpg
    simp only [φ,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      realize_graphAt,realize_groundFiberMaster]
    obtain ⟨x,hxu,hxs,e,a,ha,hxa⟩ := hn G hg hpg
    obtain ⟨D,hdu,hd⟩ := hsing x hxs hxu
    have hdB : isSubset D B := fun y hy => ((hd y).mp hy).symm ▸ hsB x hxs
    obtain ⟨y,hy,_⟩ := h.graph.entry hxs
    let Y : GroundName P := ⟨y,h.name _ _ hy⟩
    have hac := (hf.at_label (s := x) (v := hg.interpret ho.preorder Y) hg).mpr
      ⟨⟨a,ha,hxa⟩,Y,hy,rfl⟩
    obtain ⟨u,⟨d,hd',v',hv,huv⟩,hm⟩ := hc G hg hpg _ ((hg.embed_mem ho D U).mpr hdu)
      ((hg.embed_subset ho D B).mpr hdB)
      ⟨_,(hg.embed_mem ho x D).mpr ((hd x).mpr rfl),_,hac⟩
    obtain ⟨j,hj,rfl⟩ := (hg.belongs_embed_iff ho d D).mp hd'
    obtain rfl := (hd j).mp hj
    have hv' : graphAt (hg.interpret ho.preorder f) (hg.interpret ho.preorder N) v' := by
      rw [e]
      exact hv
    exact ⟨u,⟨v',hv',huv⟩,hm⟩)
  have hz' (G : Set M) (hg : GroundGeneric P R G) (hpg : p ∈ G) :
      (∃ v, graphAt (hg.interpret ho.preorder f) (hg.interpret ho.preorder N) v ∧
        graphAt (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.interpret ho.preorder z) v) ∧
      groundFiberMaster (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho B)
        (hg.interpret ho.preorder f) (hg.embed ho U) (hg.interpret ho.preorder z) := by
    have e := hz G hg hpg
    simp only [φ,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      realize_graphAt,realize_groundFiberMaster] at e
    exact e
  have hmem : groundForceMem P R p z.val Q := by
    let u : Fin 2 → GroundName P := ![z,⟨Q,h.order.1⟩]
    have hm := (groundForces_iff_generics ho.preorder hp (belongsF (0 : Fin 2) 1) u).mpr (by
      intro G hg hpg
      obtain ⟨⟨_,_,e⟩,_⟩ := hz' G hg hpg
      exact (realize_belongs _ _ _ _).mpr (((h.order.interpreted ho hg).2.1 _ _ e).1))
    exact hm
  obtain ⟨s,y,hπ,hy,he⟩ := h.append p z.val hmem
  refine ⟨s,hπ,fun G hg hpg => ⟨_,?_,hz' G hg hpg⟩⟩
  exact (hf.at_label hg).mpr ⟨⟨p,hpg,hπ⟩,⟨y,h.name _ _ hy⟩,hy,
    ((hg.interpret_eq ho.preorder _ z).mpr ⟨p,hpg,he⟩).symm⟩

end groundTwoStep
end Michael.Internal
