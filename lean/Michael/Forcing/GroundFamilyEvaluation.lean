module

public import Michael.Forcing.GroundNamedFamilies

/-! # First-order specifications for simultaneous evaluation of names -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundFamilyEvaluation (P R t Y N a : M) : Prop :=
  functionOn N Y ∧ (∀ i x, graphAt N i x → groundName P x) ∧ groundName P a ∧
    (∃ y, checkedName P t Y y ∧
      groundForces P R (functionOnF (0 : Fin 2) 1) t ![a,y]) ∧
    ∀ i x j, graphAt N i x → checkedName P t i j → groundForcedGraph P R t a j x

def groundFamilyEvaluationF (P R t Y N a : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc
  let j := Fin.last (n+2)
  functionOnF N Y ⊓
    (allQ (allQ (impQ (graphAtF N.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
      (groundNameF P.castSucc.castSucc (Fin.last (n+1))))) ⊓
    (groundNameF P a ⊓
      (exQ (checkedNameF P.castSucc t.castSucc Y.castSucc (Fin.last n) ⊓
        groundForcesF (functionOnF (0 : Fin 2) 1) P.castSucc R.castSucc t.castSucc
          ![a.castSucc,Fin.last n]) ⊓
      allQ (allQ (allQ (impQ (graphAtF (l N) i x)
        (impQ (checkedNameF (l P) (l t) i j)
          (groundForcedGraphF (l P) (l R) (l t) (l a) j x))))))))

theorem realize_groundFamilyEvaluation (P R t Y N a : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFamilyEvaluationF P R t Y N a).Realize e v ↔
      groundFamilyEvaluation (v P) (v R) (v t) (v Y) (v N) (v a) := by
  have he (y : M) : Fin.snoc v y ∘ ![a.castSucc,Fin.last n] = ![v a,y] := by
    funext j; fin_cases j <;> simp [Function.comp_def]
  simp only [groundFamilyEvaluationF,groundFamilyEvaluation,allQ,exQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,realize_functionOn,realize_graphAt,realize_groundName,
    realize_checkedName,realize_groundForces,realize_groundForcedGraph,
    Fin.snoc_last,Fin.snoc_castSucc,he]

variable [M ⊨ ZFC.theory] {P R t Y N a : M}

theorem groundFamilyEvaluation.value (h : groundFamilyEvaluation P R t Y N a)
    (ho : forcingOrder P R t) {G : Set M} (hg : GroundGeneric P R G)
    {i x : M} (hix : graphAt N i x) :
    graphAt (hg.interpret ho.preorder ⟨a,h.2.2.1⟩) (hg.embed ho i)
      (hg.interpret ho.preorder ⟨x,h.2.1 i x hix⟩) := by
  let v : Fin 3 → GroundName P := ![⟨a,h.2.2.1⟩,ho.check i,⟨x,h.2.1 i x hix⟩]
  have he : Subtype.val ∘ v = ![a,(ho.check i).val,x] := by
    funext j; fin_cases j <;> rfl
  have e := (hg.truth ho.preorder (graphAtF (0 : Fin 3) 1 2) v).mpr
    ⟨t,hg.top_mem ho,by rw [he]; exact h.2.2.2.2 i x _ hix (ho.checked i)⟩
  exact (realize_graphAt _ _ _ _ _).mp e

theorem groundFamilyEvaluation.function (h : groundFamilyEvaluation P R t Y N a)
    (ho : forcingOrder P R t) {G : Set M} (hg : GroundGeneric P R G) :
    functionOn (hg.interpret ho.preorder ⟨a,h.2.2.1⟩) (hg.embed ho Y) := by
  obtain ⟨y,hy,hf⟩ := h.2.2.2.1
  have ey : y = (ho.check Y).val := hy.unique (ho.checked Y)
  subst y
  let v : Fin 2 → GroundName P := ![⟨a,h.2.2.1⟩,ho.check Y]
  have he : Subtype.val ∘ v = ![a,(ho.check Y).val] := by
    funext j; fin_cases j <;> rfl
  have e := (hg.truth ho.preorder (functionOnF (0 : Fin 2) 1) v).mpr
    ⟨t,hg.top_mem ho,by rw [he]; exact hf⟩
  exact (realize_functionOn _ _ _ _).mp e

theorem forcingOrder.family_evaluation [Countable M] (ho : forcingOrder P R t)
    (hN : functionOn N Y) (hn : ∀ i x, graphAt N i x → groundName P x) :
    ∃ a, groundFamilyEvaluation P R t Y N a := by
  obtain ⟨a,ha⟩ := ho.name_family hN hn
  refine ⟨a.val,hN,hn,a.property,?_,?_⟩
  · refine ⟨(ho.check Y).val,ho.checked Y,?_⟩
    let v : Fin 2 → GroundName P := ![a,ho.check Y]
    have he : Subtype.val ∘ v = ![a.val,(ho.check Y).val] := by
      funext j; fin_cases j <;> rfl
    rw [← he]
    apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ v).mpr
    intro G hg _
    exact (realize_functionOn _ _ _ _).mpr (ha G hg).1
  · intro i x j hix hj
    have ej : j = (ho.check i).val := hj.unique (ho.checked i)
    subst j
    let v : Fin 3 → GroundName P := ![a,ho.check i,⟨x,hn i x hix⟩]
    have he : Subtype.val ∘ v = ![a.val,(ho.check i).val,x] := by
      funext j; fin_cases j <;> rfl
    unfold groundForcedGraph
    rw [← he]
    apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ v).mpr
    intro G hg _
    exact (realize_graphAt _ _ _ _ _).mpr
      ((ha G hg).2 _ _ |>.mpr ⟨i,hN.domain hix,rfl,⟨x,hn i x hix⟩,hix,rfl⟩)

end Michael.Internal
