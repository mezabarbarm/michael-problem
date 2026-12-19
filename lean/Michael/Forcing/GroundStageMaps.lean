module

public import Michael.Forcing.GroundStageCofinal
public import Michael.Forcing.GroundProductTopology

/-! # Closure of continuous stage sequences under internal functions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundStageMaps (A Q S i j : M) : Prop :=
  ∀ E D, graphAt S i E → graphAt S j D →
    ∀ x y, belongs x E → belongs x A → graphAt Q x y → belongs y D

def groundStageMapsF (A Q S i j : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let r := fun k : Fin (n+2) => k.castSucc.castSucc
  let E := (Fin.last n).castSucc
  let D := Fin.last (n+1)
  let x := (Fin.last (n+2)).castSucc
  let y := Fin.last (n+3)
  allQ (allQ (impQ (graphAtF (l S) (l i) E) (impQ (graphAtF (l S) (l j) D)
    (allQ (allQ (impQ (belongsF x (r E)) (impQ (belongsF x (r (l A)))
      (impQ (graphAtF (r (l Q)) x y) (belongsF y (r D))))))))))

theorem realize_groundStageMaps (A Q S i j : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundStageMapsF A Q S i j).Realize e v ↔
      groundStageMaps (v A) (v Q) (v S) (v i) (v j) := by
  simp only [groundStageMapsF,groundStageMaps,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_graphAt,realize_belongs,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundStageOrdinalBound (A Q S i b : M) : Prop :=
  ∀ E, graphAt S i E → ∀ x y, belongs x E → belongs x A → graphAt Q x y → belongs y b

def groundStageOrdinalBoundF (A Q S i b : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let E := Fin.last n
  let x := (Fin.last (n+1)).castSucc
  let y := Fin.last (n+2)
  allQ (impQ (graphAtF S.castSucc i.castSucc E) (allQ (allQ
    (impQ (belongsF x E.castSucc.castSucc) (impQ (belongsF x (l A))
      (impQ (graphAtF (l Q) x y) (belongsF y (l b))))))))

theorem realize_groundStageOrdinalBound (A Q S i b : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundStageOrdinalBoundF A Q S i b).Realize e v ↔
      groundStageOrdinalBound (v A) (v Q) (v S) (v i) (v b) := by
  simp only [groundStageOrdinalBoundF,groundStageOrdinalBound,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_graphAt,realize_belongs,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {S A B K κ Y Q F δ E : M}

theorem groundStageCover.small_capture (hs : groundStageCover S B κ)
    (hS : functionOn S κ) (hm : groundIncreasingStages S)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hYB : isSubset Y B) (hYK : embeds Y K) :
    ∃ j, belongs j κ ∧ ∀ D, graphAt S j D → isSubset Y D := by
  let φ : Code 4 := belongsF 3 0 ⊓ exQ (graphAtF 1 3 4 ⊓ belongsF 2 4)
  have eq (x i : M) : φ.Realize default (Fin.snoc (Fin.snoc ![κ,S] x) i) ↔
      belongs i κ ∧ ∃ E, graphAt S i E ∧ belongs x E := by
    simp only [φ,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      realize_graphAt,realize_belongs]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize Y φ ![κ,S] (by
    intro x hx
    exact (hs x (hYB x hx)).imp (fun i hi => (eq x i).mpr hi))
  simp only [eq] at he
  have hf := hF.bounded_by (fun x i hxi => (he x i hxi).1)
  obtain ⟨j,hj,hbound⟩ := hκ.bounded hk hYK hf
  refine ⟨j,hj,?_⟩
  intro D hjD x hx
  obtain ⟨i,hxi,_⟩ := hF.entry hx
  obtain ⟨E,hiE,hxE⟩ := (he x i hxi).2
  exact hm i j E D hiE hjD ((hκ.cardinal.1.member hj).1 i (hbound x i hxi)) x hxE

theorem groundSmallStages.map_bounds (hS : groundSmallStages S B K κ)
    (hs : groundStageCover S B κ) (hm : groundIncreasingStages S)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K) (hQ : functionGraph Q A B) :
    ∃ F, functionGraph F κ κ ∧ ∀ i j, graphAt F i j → groundStageMaps A Q S i j := by
  let φ : Code 6 := belongsF 5 0 ⊓ groundStageMapsF 1 2 3 4 5
  have eq (i j : M) : φ.Realize default (Fin.snoc (Fin.snoc ![κ,A,Q,S] i) j) ↔
      belongs j κ ∧ groundStageMaps A Q S i j := by
    simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_groundStageMaps]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize κ φ ![κ,A,Q,S] (by
    intro i hi
    obtain ⟨E,hiE,_⟩ := hS.1.entry hi
    obtain ⟨D,hD,_⟩ := ground_intersection_set E A
    have hdA : isSubset D A := fun x hx => ((hD x).mp hx).2
    have hdK : embeds D K := (hS.2 i E hiE).2.of_subset (fun x hx => ((hD x).mp hx).1)
    obtain ⟨Y,hY,_⟩ := ground_graph_image hQ hdA
    obtain ⟨j,hj,hcap⟩ := hs.small_capture hS.1 hm hκ hk
      (hY.subset hQ hdA) ((hY.embeds hQ hdA).trans hdK)
    refine ⟨j,(eq i j).mpr ⟨hj,?_⟩⟩
    intro E' D' hiE' hjD' x y hxE' hxA hxy
    have hxE : belongs x E := (hS.1.single hiE' hiE) ▸ hxE'
    exact hcap D' hjD' y ((hY y).mpr ⟨x,(hD x).mpr ⟨hxE,hxA⟩,hxy⟩))
  simp only [eq] at he
  exact ⟨F,hF.bounded_by (fun i j hij => (he i j hij).1),fun i j hij => (he i j hij).2⟩

theorem groundSmallStages.ordinal_bounds (hS : groundSmallStages S B K κ)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K) (hQ : functionGraph Q A κ) :
    ∃ F, functionGraph F κ κ ∧ ∀ i j, graphAt F i j → groundStageOrdinalBound A Q S i j := by
  let φ : Code 6 := belongsF 5 0 ⊓ groundStageOrdinalBoundF 1 2 3 4 5
  have eq (i j : M) : φ.Realize default (Fin.snoc (Fin.snoc ![κ,A,Q,S] i) j) ↔
      belongs j κ ∧ groundStageOrdinalBound A Q S i j := by
    simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_groundStageOrdinalBound]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize κ φ ![κ,A,Q,S] (by
    intro i hi
    obtain ⟨E,hiE,_⟩ := hS.1.entry hi
    obtain ⟨D,hD,_⟩ := ground_intersection_set E A
    have hdA : isSubset D A := fun x hx => ((hD x).mp hx).2
    have hdK : embeds D K := (hS.2 i E hiE).2.of_subset (fun x hx => ((hD x).mp hx).1)
    obtain ⟨j,hj,hbound⟩ := hQ.small_image_bound hκ hk hdA hdK
    refine ⟨j,(eq i j).mpr ⟨hj,?_⟩⟩
    intro E' hiE' x y hxE' hxA hxy
    have hxE : belongs x E := (hS.1.single hiE' hiE) ▸ hxE'
    exact hbound x y ((hD x).mpr ⟨hxE,hxA⟩) hxy)
  simp only [eq] at he
  exact ⟨F,hF.bounded_by (fun i j hij => (he i j hij).1),fun i j hij => (he i j hij).2⟩

theorem groundStageMaps.reflected (hF : functionGraph F κ κ)
    (hmap : ∀ i j, graphAt F i j → groundStageMaps A Q S i j)
    (hS : functionOn S κ) (hm : groundIncreasingStages S)
    (hκ : ordinalSet κ) (hδ : belongs δ κ) (hc : groundClosedFunction F δ)
    (hcont : groundStageContinuousAt S δ) (hE : graphAt S δ E) :
    ∀ x y, belongs x E → belongs x A → graphAt Q x y → belongs y E := by
  intro x y hx hxA hxy
  obtain ⟨i,hi,D,hiD,hxD⟩ := hcont E hE x hx
  obtain ⟨j,hj,hij,_⟩ := hF.2 i (hκ.1 δ hδ i hi)
  obtain ⟨D',hjD',_⟩ := hS.entry hj
  exact hm j δ D' E hjD' hE ((hκ.member hδ).1 j (hc i j hi hij)) y
    (hmap i j hij D D' hiD hjD' x y hxD hxA hxy)

theorem groundStageOrdinalBound.reflected (hF : functionGraph F κ κ)
    (hbound : ∀ i j, graphAt F i j → groundStageOrdinalBound A Q S i j)
    (hκ : ordinalSet κ) (hδ : belongs δ κ) (hc : groundClosedFunction F δ)
    (hcont : groundStageContinuousAt S δ) (hE : graphAt S δ E) :
    ∀ x y, belongs x E → belongs x A → graphAt Q x y → belongs y δ := by
  intro x y hx hxA hxy
  obtain ⟨i,hi,D,hiD,hxD⟩ := hcont E hE x hx
  obtain ⟨j,_,hij,_⟩ := hF.2 i (hκ.1 δ hδ i hi)
  exact (hκ.member hδ).1 j (hc i j hi hij) y (hbound i j hij D hiD x y hxD hxA hxy)

end Michael.Internal
