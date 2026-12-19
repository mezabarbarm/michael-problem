module

public import Michael.Forcing.GroundDownStar

/-! # Bounds on the indices of internal countable subcovers -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundIndexedTube (V α X D : M) : Prop :=
  ∀ x, belongs x X → ∀ f, belongs f D →
    ∃ i, belongs i α ∧ ∃ U, graphAt V i U ∧ graphAt U x f

def groundIndexedTubeF (V α X D : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let x := (Fin.last n).castSucc.castSucc.castSucc
  let f := (Fin.last (n+1)).castSucc.castSucc
  let i := (Fin.last (n+2)).castSucc
  let U := Fin.last (n+3)
  allQ (impQ (belongsF (Fin.last n) X.castSucc)
    (allQ (impQ (belongsF (Fin.last (n+1)) D.castSucc.castSucc)
      (exQ (belongsF (Fin.last (n+2)) α.castSucc.castSucc.castSucc ⊓
        exQ (graphAtF (l V) i U ⊓ graphAtF U x f))))))

theorem realize_groundIndexedTube (V α X D : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundIndexedTubeF V α X D).Realize e v ↔ groundIndexedTube (v V) (v α) (v X) (v D) := by
  simp only [groundIndexedTubeF,groundIndexedTube,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w μ κ V F E X D Q α β : M}

theorem covers.tube (hc : covers Q E) (hQ : cartesian Q X D) : groundTubeCover X D E := by
  intro x hx f hf
  obtain ⟨p,hp⟩ := pairCode_exists x f
  obtain ⟨U,hUE,hpU⟩ := hc p ((hQ p).mpr ⟨x,hx,f,hf,hp⟩)
  exact ⟨U,hUE,p,hpU,hp⟩

theorem groundTubeCover.covers (hc : groundTubeCover X D E) (hQ : cartesian Q X D) :
    covers Q E := by
  intro p hp
  obtain ⟨x,hx,f,hf,hpair⟩ := (hQ p).mp hp
  obtain ⟨U,hUE,hUxf⟩ := hc x hx f hf
  exact ⟨U,hUE,(graphAt_iff hpair U).mp hUxf⟩

omit [M ⊨ ZFC.theory] in
theorem groundIndexedTube.mono (h : groundIndexedTube V α X D) (hab : isSubset α β) :
    groundIndexedTube V β X D := by
  intro x hx f hf
  obtain ⟨i,hi,U,hiU,hxf⟩ := h x hx f hf
  exact ⟨i,hab i hi,U,hiU,hxf⟩

theorem ground_index_bound (hκ : groundHartogs μ κ) (hμ : groundIndexSize μ)
    (hwm : embeds w μ) (hV : surjectiveGraph V κ F) (hEF : isSubset E F)
    (hEc : embeds E w) : ∃ α, belongs α κ ∧
      ∀ U, belongs U E → ∃ i, belongs i α ∧ graphAt V i U := by
  obtain ⟨G,hG,hG'⟩ := ground_uniformize E (belongsF 3 0 ⊓ graphAtF 1 3 2) ![κ,V] (by
    intro U hU
    obtain ⟨i,hi,hiU⟩ := hV.2 U (hEF U hU)
    refine ⟨i,?_⟩
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    exact ⟨hi,hiU⟩)
  have hg (U i : M) (hUi : graphAt G U i) : belongs i κ ∧ graphAt V i U := by
    have h := hG' U i hUi
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_graphAt] at h
    exact h
  obtain ⟨Y,hGY⟩ := hG
  have hGκ : functionGraph G E κ := hGY.restrict_range (fun U i hUi => (hg U i hUi).1)
  obtain ⟨α,hα,hbound⟩ := hκ.bounded hμ (hEc.trans hwm) hGκ
  refine ⟨α,hα,fun U hUE => ?_⟩
  obtain ⟨i,_,hUi,_⟩ := hGκ.2 U hUE
  exact ⟨i,hbound U i hUi,(hg U i hUi).2⟩

theorem groundIndexedTube.of_countable (hκ : groundHartogs μ κ) (hμ : groundIndexSize μ)
    (hwm : embeds w μ) (hV : surjectiveGraph V κ F) (hEF : isSubset E F)
    (hEc : embeds E w) (hc : groundTubeCover X D E) :
    ∃ α, belongs α κ ∧ groundIndexedTube V α X D := by
  obtain ⟨α,hα,hbound⟩ := ground_index_bound hκ hμ hwm hV hEF hEc
  refine ⟨α,hα,fun x hx f hf => ?_⟩
  obtain ⟨U,hUE,hUxf⟩ := hc x hx f hf
  obtain ⟨i,hi,hiU⟩ := hbound U hUE
  exact ⟨i,hi,U,hiU,hUxf⟩

end Michael.Internal
