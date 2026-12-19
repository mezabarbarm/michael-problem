module

public import Michael.Forcing.GroundStageRank
public import Michael.Model.GroundDelay

/-! # Cofinal ranks and simultaneous closure functions for stage sequences -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundStageCover (S B κ : M) : Prop :=
  ∀ x, belongs x B → ∃ i, belongs i κ ∧ ∃ E, graphAt S i E ∧ belongs x E

def groundIncreasingStages (S : M) : Prop :=
  ∀ i j E D, graphAt S i E → graphAt S j D → isSubset i j → isSubset E D

def groundStageHigh (R S i j : M) : Prop :=
  ∃ E x α, graphAt S j E ∧ belongs x E ∧ graphAt R x α ∧ belongs i α

def groundStageHighF (R S i j : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let E := (Fin.last n).castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc
  let a := Fin.last (n+2)
  exQ (exQ (exQ (graphAtF (l S) (l j) E ⊓
    (belongsF x E ⊓ (graphAtF (l R) x a ⊓ belongsF (l i) a)))))

theorem realize_groundStageHigh (R S i j : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundStageHighF R S i j).Realize e v ↔
      groundStageHigh (v R) (v S) (v i) (v j) := by
  simp only [groundStageHighF,groundStageHigh,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {R S B K κ F F₁ F₂ δ E : M}

theorem groundStageCover.rank_stages (hs : groundStageCover S B κ)
    (hr : groundRankCofinal R B κ) :
    ∃ F, functionGraph F κ κ ∧ ∀ i j, graphAt F i j → groundStageHigh R S i j := by
  obtain ⟨F,hF,he⟩ := ground_uniformize κ
    (belongsF 4 0 ⊓ groundStageHighF 1 2 3 4) ![κ,R,S] (by
      intro i hi
      obtain ⟨x,hx,a,hxa,hia⟩ := hr i hi
      obtain ⟨j,hj,E,hjE,hxE⟩ := hs x hx
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundStageHigh]
      exact ⟨j,hj,E,x,a,hjE,hxE,hxa,hia⟩)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundStageHigh] at he
  exact ⟨F,hF.bounded_by (fun i j hij => (he i j hij).1),fun i j hij => (he i j hij).2⟩

theorem groundStageHigh.reflected (hF : functionGraph F κ κ)
    (hhigh : ∀ i j, graphAt F i j → groundStageHigh R S i j)
    (hs : functionOn S κ) (hm : groundIncreasingStages S)
    (hκ : ordinalSet κ) (hδ : belongs δ κ)
    (hc : groundClosedFunction F δ) (he : graphAt S δ E) :
    ∀ i, belongs i δ → ∃ x, belongs x E ∧ ∃ a, graphAt R x a ∧ belongs i a := by
  intro i hi
  obtain ⟨j,_,hij,_⟩ := hF.2 i (hκ.1 δ hδ i hi)
  obtain ⟨D,x,a,hjD,hxD,hxa,hia⟩ := hhigh i j hij
  exact ⟨x,hm j δ D E hjD he ((hκ.member hδ).1 j (hc i j hi hij)) x hxD,a,hxa,hia⟩

theorem functionGraph.pair_majorant (h₁ : functionGraph F₁ κ κ)
    (h₂ : functionGraph F₂ κ κ) (hκ : groundHartogs K κ) (hk : groundIndexSize K) :
    ∃ F, functionGraph F κ κ ∧ ∀ i j, graphAt F i j →
      (∀ a, graphAt F₁ i a → belongs a j) ∧ (∀ b, graphAt F₂ i b → belongs b j) := by
  let φ : Code 5 := belongsF 4 0 ⊓
    (allQ (impQ (graphAtF 1 3 5) (belongsF 5 4)) ⊓
      allQ (impQ (graphAtF 2 3 5) (belongsF 5 4)))
  have eq (i j : M) : φ.Realize default (Fin.snoc (Fin.snoc ![κ,F₁,F₂] i) j) ↔
      belongs j κ ∧ (∀ a, graphAt F₁ i a → belongs a j) ∧
        (∀ b, graphAt F₂ i b → belongs b j) := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,realize_graphAt,realize_belongs]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize κ φ ![κ,F₁,F₂] (by
    intro i hi
    obtain ⟨a,ha,hia,_⟩ := h₁.2 i hi
    obtain ⟨b,hb,hib,_⟩ := h₂.2 i hi
    obtain ⟨j,hj,haj,hbj⟩ := hκ.pair_bound hk ha hb
    refine ⟨j,(eq i j).mpr ⟨hj,?_,?_⟩⟩
    · intro a' hia'
      exact (h₁.single hi hia hia') ▸ haj
    · intro b' hib'
      exact (h₂.single hi hib hib') ▸ hbj)
  simp only [eq] at he
  exact ⟨F,hF.bounded_by (fun i j hij => (he i j hij).1),fun i j hij => (he i j hij).2⟩

theorem groundClosedFunction.of_majorant (h : groundClosedFunction F δ)
    (hF : functionGraph F κ κ) (hδ : isSubset δ κ) (ht : transitiveSet δ)
    (he : ∀ i j, graphAt F i j → ∀ a, graphAt F₁ i a → belongs a j) :
    groundClosedFunction F₁ δ := by
  intro i a hi hia
  obtain ⟨j,_,hij,_⟩ := hF.2 i (hδ i hi)
  exact ht j (h i j hi hij) a (he i j hij a hia)

end Michael.Internal
