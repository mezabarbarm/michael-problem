module

public import Michael.Ultra.GroundSlowDomination

/-! # Internal code for the graph of the slow image -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundSlowPeakF (v y : Fin n) : Code n :=
  let k := (Fin.last n).castSucc
  let b := Fin.last (n+1)
  let j := (Fin.last (n+2)).castSucc
  let c := Fin.last (n+3)
  allQ (allQ (impQ (graphAtF y.castSucc.castSucc k b)
    (allQ (allQ (impQ (isSubsetF j k.castSucc.castSucc)
      (impQ (graphAtF v.castSucc.castSucc.castSucc.castSucc j c)
        (isSubsetF c b.castSucc.castSucc)))) ⊓
    exQ (isSubsetF (Fin.last (n+2)) k.castSucc ⊓
      graphAtF v.castSucc.castSucc.castSucc (Fin.last (n+2)) b.castSucc))))

theorem realize_groundSlowPeak (v y : Fin n) (e : Empty → M) (σ : Fin n → M) :
    (groundSlowPeakF v y).Realize e σ ↔ groundSlowPeak (σ v) (σ y) := by
  simp only [groundSlowPeakF,groundSlowPeak,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
    realize_isSubset,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundSlowBlockF (l m r t v : Fin n) : Code n :=
  let b := Fin.last (n+1)
  let j := (Fin.last n).castSucc
  let a := fun i : Fin n => i.castSucc.castSucc
  allQ (allQ (impQ (belongsF j (a l)) (impQ (graphAtF (a v) j b) (isSubsetF b (a r))))) ⊓
    allQ (allQ (impQ (isSubsetF (a l) j) (impQ (belongsF j (a m))
      (impQ (graphAtF (a v) j b) (graphAtF (a t) j b)))))

theorem realize_groundSlowBlock (l m r t v : Fin n) (e : Empty → M) (σ : Fin n → M) :
    (groundSlowBlockF l m r t v).Realize e σ ↔
      groundSlowBlock (σ l) (σ m) (σ r) (σ t) (σ v) := by
  simp only [groundSlowBlockF,groundSlowBlock,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_isSubset,realize_belongs,
    realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundSlowValue (w B E L U C F y : M) : Prop :=
  ∃ v, groundLabelWord w B E F ∧ functionGraph v w w ∧ functionGraph y w w ∧
    groundSlowPeak v y ∧ ∀ i l m r t, graphAt L i l → graphAt U i m →
      graphAt C i r → graphAt F i t → groundSlowBlock l m r t v

def groundSlowValueF (w B E L U C F y : Fin n) : Code n :=
  let v := Fin.last n
  let a := fun i : Fin (n+1) => i.castSucc.castSucc.castSucc.castSucc.castSucc
  let i := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc
  let l := (Fin.last (n+2)).castSucc.castSucc.castSucc
  let m := (Fin.last (n+3)).castSucc.castSucc
  let r := (Fin.last (n+4)).castSucc
  let t := Fin.last (n+5)
  let z := fun k : Fin n => a k.castSucc
  let b := allQ (allQ (allQ (allQ (allQ
    (impQ (graphAtF (z L) i l) (impQ (graphAtF (z U) i m)
      (impQ (graphAtF (z C) i r) (impQ (graphAtF (z F) i t) (groundSlowBlockF l m r t (a v))))))))))
  exQ (groundLabelWordF w.castSucc B.castSucc E.castSucc F.castSucc ⊓
    (functionGraphF v w.castSucc w.castSucc ⊓ (functionGraphF y.castSucc w.castSucc w.castSucc ⊓
      (groundSlowPeakF v y.castSucc ⊓ b))))

theorem realize_groundSlowValue (w B E L U C F y : Fin n) (e : Empty → M) (σ : Fin n → M) :
    (groundSlowValueF w B E L U C F y).Realize e σ ↔
      groundSlowValue (σ w) (σ B) (σ E) (σ L) (σ U) (σ C) (σ F) (σ y) := by
  simp only [groundSlowValueF,groundSlowValue,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
    realize_groundLabelWord,realize_functionGraph,realize_groundSlowPeak,realize_groundSlowBlock,
    realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w B E L U C X F y : M}

theorem groundSlowImage.set (hX : baireSpace X w) (B E L U C : M) :
    ∃ K, ∀ y, belongs y K ↔ groundSlowImage w B E L U C y := by
  obtain ⟨K,hK⟩ := ground_separate X (exQ (groundSlowValueF 0 1 2 3 4 5 7 6)) ![w,B,E,L,U,C]
  simp only [exQ,BoundedFormula.realize_ex,realize_groundSlowValue] at hK
  change ∀ y, belongs y K ↔ belongs y X ∧ groundSlowImage w B E L U C y at hK
  refine ⟨K,fun y => (hK y).trans ⟨And.right,fun h => ⟨(hX y).mpr ?_,h⟩⟩⟩
  obtain ⟨_,_,_,_,hy,_⟩ := h
  exact hy

end Michael.Internal
