module

public import Michael.Forcing.GroundClosureAbove

/-! # Uniform closure below a condition

The cut is chosen in the ground model from the complete decision table.
The original condition forces closure at that cut in every generic extension.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundClosedFunction (f δ : M) : Prop :=
  ∀ x y, belongs x δ → graphAt f x y → belongs y δ

def groundClosedFunctionF (f δ : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc
  let x := (Fin.last n).castSucc
  let y := Fin.last (n+1)
  allQ (allQ (impQ (belongsF x (l δ))
    (impQ (graphAtF (l f) x y) (belongsF y (l δ)))))

theorem realize_groundClosedFunction (f δ : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundClosedFunctionF f δ).Realize e v ↔ groundClosedFunction (v f) (v δ) := by
  simp only [groundClosedFunctionF,groundClosedFunction,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs,
    realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] [Countable M]
variable {P R t p w K κ α : M} {ho : forcingOrder P R t} {f : GroundName P}

theorem forcingOrder.forcesFunction.closed_cut_above
    (h : ho.forcesFunction p f κ κ) (hp : belongs p P)
    (hw : omegaSet w) (hK : groundHartogs w K) (hκ : groundHartogs K κ)
    (hk : groundIndexSize K) (hc : groundChainBound P R K) (hα : belongs α κ) :
    ∃ δ, belongs δ κ ∧ belongs α δ ∧ groundCountableBounds w δ ∧
      groundForces P R (groundClosedFunctionF (0 : Fin 2) 1) p
        ![f.val,(ho.check δ).val] := by
  obtain ⟨W,hW,hWe⟩ := h.table
  obtain ⟨F,hF,hbound⟩ := hW.bounds ho.preorder hc hκ hk
  obtain ⟨δ,hδ,hαδ,hδc,hclosed⟩ := hκ.closed_point_above hk hK hw hα hF
  refine ⟨δ,hδ,hαδ,hδc,?_⟩
  let V : Fin 2 → GroundName P := ![f,ho.check δ]
  have hV : Subtype.val ∘ V = ![f.val,(ho.check δ).val] := by
    funext i
    fin_cases i <;> rfl
  rw [← hV]
  apply (groundForces_iff_generics ho.preorder hp (groundClosedFunctionF (0 : Fin 2) 1) V).mpr
  intro G hg hpG
  let _ := hg.zfc ho
  apply (realize_groundClosedFunction _ _ _ _).mpr
  change groundClosedFunction (hg.interpret ho.preorder f) (hg.embed ho δ)
  intro x y hx hxy
  obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x δ).mp hx
  have hxκ := hκ.cardinal.1.1 δ hδ x hx0
  have hfun := (hg.function_iff ho f κ κ).mpr ⟨p,hpG,h⟩
  obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff ho y κ).mp
    (hfun.value ((hg.embed_mem ho x κ).mpr hxκ) hxy)
  obtain ⟨q,hq,hval⟩ := (hg.value_iff ho f x y).mp hxy
  obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hpG hq
  have hrval : ho.decidesValue r f x y :=
    groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
      (v := ![f.val,(ho.check x).val,(ho.check y).val]) hval ho.preorder hrq
  obtain ⟨z,_,hxz,_⟩ := hF.2 x hxκ
  have hyz := hbound x z hxz r y
    ⟨hrp,hy,(hWe r (hg.domain hr) x hxκ y hy).mpr hrval⟩
  exact (hg.embed_mem ho y δ).mpr
    ((hκ.cardinal.1.member hδ).1 z (hclosed x z hx0 hxz) y hyz)

end Michael.Internal
