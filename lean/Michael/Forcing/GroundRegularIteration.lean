module

public import Michael.Forcing.GroundRegularStage
public import Michael.Forcing.GroundTableChoice

/-!
# Iteration of an internally specified family of bounded named orders

The input formula can leave the choice of names and the indexing
injection unspecified. Its parameters are followed by the index, the
previous tables, the prefix order with its greatest condition, and
three proposed names. Internal selection is made on the resulting
bounded tables, so no common rank bound on the proposed names is needed.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n r : ℕ}
variable {κ K L ω P R Q Z m Y i t : M}

theorem groundRegularStage.bound (h : groundRegularStage P R Q Z m K Y i t) :
    groundTableBound t P Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := h
  intro a ha
  obtain ⟨p,hp,x,hx,y,hy,_,h⟩ := (ht a).mp ha
  exact ⟨p,hp,x,hx,y,hy,h⟩

/-- The three output names denote the carrier, order and greatest point. -/
def groundIterandSpec (φ : Code (n+8)) (v : Fin n → M) (α T P R b Q Z m : M) : Prop :=
  φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v α) T) P) R) b) Q) Z) m)

def groundIterandSpecF (φ : Code (n+8)) (a : Fin n → Fin r)
    (α T P R b Q Z m : Fin r) : Code r :=
  groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a α) T) P) R) b) Q) Z) m)

theorem realize_groundIterandSpec (φ : Code (n+8)) (a : Fin n → Fin r)
    (α T P R b Q Z m : Fin r) (v : Fin r → M) :
    (groundIterandSpecF φ a α T P R b Q Z m).Realize default v ↔
      groundIterandSpec φ (v ∘ a) (v α) (v T) (v P) (v R) (v b) (v Q) (v Z) (v m) := by
  simp only [groundIterandSpecF,groundIterandSpec,realize_groundReindex,Fin.comp_snoc]

def groundRegularRecipe (φ : Code (n+8)) (v : Fin n → M) (K L ω α T t : M) : Prop :=
  ∃ P R b Q Z m Y i, groundHistories P α L ω ∧ groundHistoryOrder R P T α ∧
    groundBlank b α ∧ forcingOrder P R b ∧ graphAt L α Y ∧
    groundIterandSpec φ v α T P R b Q Z m ∧ groundRegularStage P R Q Z m K Y i t

def groundRegularRecipeF (φ : Code (n+8)) : Code (n+3+3) :=
  let l := fun k : Fin (n+6) =>
    k.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let a := fun k : Fin n => l k.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let K := l (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
  let L := l (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc
  let ω := l (Fin.last (n+2)).castSucc.castSucc.castSucc
  let α := l (Fin.last (n+3)).castSucc.castSucc
  let T := l (Fin.last (n+4)).castSucc
  let t := l (Fin.last (n+5))
  let P := (Fin.last (n+6)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let R := (Fin.last (n+7)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let b := (Fin.last (n+8)).castSucc.castSucc.castSucc.castSucc.castSucc
  let Q := (Fin.last (n+9)).castSucc.castSucc.castSucc.castSucc
  let Z := (Fin.last (n+10)).castSucc.castSucc.castSucc
  let m := (Fin.last (n+11)).castSucc.castSucc
  let Y := (Fin.last (n+12)).castSucc
  let i := Fin.last (n+13)
  exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ
    (groundHistoriesF P α L ω ⊓ (groundHistoryOrderF R P T α ⊓
      (groundBlankF b α ⊓ (forcingOrderF P R b ⊓ (graphAtF L α Y ⊓
        (groundIterandSpecF φ a α T P R b Q Z m ⊓ groundRegularStageF P R Q Z m K Y i t)))))))))))))

theorem realize_groundRegularRecipe (φ : Code (n+8)) (v : Fin n → M)
    (K L ω α T t : M) :
    groundStep (groundRegularRecipeF φ) (Fin.snoc (Fin.snoc (Fin.snoc v K) L) ω) α T t ↔
      groundRegularRecipe φ v K L ω α T t := by
  simp only [groundRegularRecipeF,groundRegularRecipe,groundStep,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundHistories,realize_groundHistoryOrder,
    realize_groundBlank,realize_forcingOrder,realize_graphAt,realize_groundIterandSpec,
    realize_groundRegularStage,Fin.snoc_last,Fin.snoc_castSucc]
  simp only [Function.comp_def,Fin.snoc_castSucc]

/-- Given a definable supply of forced orders with sufficiently few
immediate children, construct the entire internal history order. Each
entry admits a witness to the original specification on its prefix. -/
theorem ground_regular_iteration [M ⊨ ZFC.theory] (hκ : ordinalSet κ)
    (hl : groundAlphabet κ K L) (ω : M) (φ : Code (n+8)) (v : Fin n → M)
    (hstep : ∀ α, belongs α κ → ∀ T, functionOn T α → ∀ P R b,
      groundHistories P α L ω → groundHistoryOrder R P T α → groundBlank b α →
      forcingOrder P R b → ∃ Q Z m J, groundIterandSpec φ v α T P R b Q Z m ∧
        groundRegularOrder P R Q Z m ∧ groundChildren J Q ∧ embeds J K) :
    ∃ T H R b, groundRules T κ L ω ∧
      (∀ α t, graphAt T α t → ∃ S, groundRestriction S T α ∧
        groundRegularRecipe φ v K L ω α S t) ∧
      groundHistories H κ L ω ∧ groundHistoryOrder R H T κ ∧ groundBlank b κ ∧
      forcingOrder H R b := by
  obtain ⟨T,H,R,b,hT,he,hH,hR,hb,ho⟩ := ground_iteration_choice hκ hl ω
    (groundRegularRecipeF φ) (Fin.snoc (Fin.snoc (Fin.snoc v K) L) ω) (by
      intro α ha S hs P R b Y hp hr hb ho hy
      obtain ⟨Q,Z,m,J,hφ,hz,hj,i,hi⟩ := hstep α ha S hs P R b hp hr hb ho
      obtain ⟨t,⟨ht,hlaws⟩,_⟩ := hz.stage ho.preorder hj hi hl hκ ha hy hp hr
      exact ⟨t,(realize_groundRegularRecipe _ _ _ _ _ _ _ _).mpr
        ⟨P,R,b,Q,Z,m,Y,i,hp,hr,hb,ho,hy,hφ,ht⟩,hlaws,ht.bound⟩)
  refine ⟨T,H,R,b,hT,?_,hH,hR,hb,ho⟩
  intro α t ht
  obtain ⟨S,hs,hsT,hφ⟩ := he α t ht
  exact ⟨S,⟨hs,hsT⟩,(realize_groundRegularRecipe _ _ _ _ _ _ _ _).mp hφ⟩

end Michael.Internal
