module

public import Michael.Forcing.GroundRealStages
public import Michael.Forcing.GroundForcedClosure
public import Michael.Forcing.GroundSuccessorPreservation

/-! # Rank bounds for a small internal sequence of stages -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundSmallStages (S B K κ : M) : Prop :=
  functionOn S κ ∧ ∀ i E, graphAt S i E → isSubset E B ∧ embeds E K

def groundSmallStagesF (S B K κ : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let E := Fin.last (n+1)
  functionOnF S κ ⊓ allQ (allQ (impQ (graphAtF (l S) i E)
    (isSubsetF E (l B) ⊓ embedsF E (l K))))

theorem realize_groundSmallStages (S B K κ : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundSmallStagesF S B K κ).Realize e v ↔ groundSmallStages (v S) (v B) (v K) (v κ) := by
  simp only [groundSmallStagesF,groundSmallStages,allQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_functionOn,realize_graphAt,realize_isSubset,realize_embeds,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundStageContinuousAt (S δ : M) : Prop :=
  ∀ E, graphAt S δ E → ∀ x, belongs x E →
    ∃ i, belongs i δ ∧ ∃ D, graphAt S i D ∧ belongs x D

def groundStageRankBound (R S i b : M) : Prop :=
  ∀ E, graphAt S i E → ∀ x α, belongs x E → graphAt R x α → belongs α b

def groundStageRankBoundF (R S i b : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let E := Fin.last n
  let x := (Fin.last (n+1)).castSucc
  let a := Fin.last (n+2)
  allQ (impQ (graphAtF S.castSucc i.castSucc E) (allQ (allQ
    (impQ (belongsF x E.castSucc.castSucc)
      (impQ (graphAtF (l R) x a) (belongsF a (l b)))))))

theorem realize_groundStageRankBound (R S i b : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundStageRankBoundF R S i b).Realize e v ↔
      groundStageRankBound (v R) (v S) (v i) (v b) := by
  simp only [groundStageRankBoundF,groundStageRankBound,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_graphAt,realize_belongs,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {R S B E K κ w F δ : M}

theorem functionGraph.small_image_bound (hr : functionGraph R B κ)
    (hκ : groundHartogs K κ) (hk : groundIndexSize K)
    (hEB : isSubset E B) (hEK : embeds E K) :
    ∃ b, belongs b κ ∧ ∀ x α, belongs x E → graphAt R x α → belongs α b := by
  have hon : functionOn R B := ⟨κ,hr⟩
  obtain ⟨f,hf,hfR⟩ := ground_graph_restrict R E κ
    (fun x hx => by
      obtain ⟨y,hy,hxy,_⟩ := hr.2 x (hEB x hx)
      exact ⟨y,hy,hxy⟩)
    (fun x hx _ _ => hr.single (hEB x hx))
  have hres : groundRestriction f R E := ⟨⟨κ,hf⟩,hfR⟩
  obtain ⟨b,hb,hbound⟩ := hκ.bounded hk hEK hf
  exact ⟨b,hb,fun x α hx hxα => hbound x α ((hres.at_iff hon hx α).mpr hxα)⟩

theorem groundSmallStages.rank_bounds (hS : groundSmallStages S B K κ)
    (hr : functionGraph R B κ) (hκ : groundHartogs K κ) (hk : groundIndexSize K) :
    ∃ F, functionGraph F κ κ ∧ ∀ i b, graphAt F i b → groundStageRankBound R S i b := by
  let φ : Code 5 := belongsF 4 0 ⊓ groundStageRankBoundF 1 2 3 4
  have eq (i b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![κ,R,S] i) b) ↔
      belongs b κ ∧ groundStageRankBound R S i b := by
    simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_groundStageRankBound]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize κ φ ![κ,R,S] (by
    intro i hi
    obtain ⟨E,hiE,_⟩ := hS.1.entry hi
    obtain ⟨hEB,hEK⟩ := hS.2 i E hiE
    obtain ⟨b,hb,hbound⟩ := hr.small_image_bound hκ hk hEB hEK
    refine ⟨b,(eq i b).mpr ⟨hb,?_⟩⟩
    intro E' hiE' x α hx hxα
    have e := hS.1.single hiE' hiE
    exact hbound x α (e ▸ hx) hxα)
  simp only [eq] at he
  obtain ⟨A,hF⟩ := hF
  exact ⟨F,hF.restrict_range (fun i b hib => (he i b hib).1),
    fun i b hib => (he i b hib).2⟩

theorem groundStageRankBound.reflected_below (hF : functionGraph F κ κ)
    (hbound : ∀ i b, graphAt F i b → groundStageRankBound R S i b)
    (hκ : ordinalSet κ) (hδ : belongs δ κ)
    (hc : groundClosedFunction F δ) (hcont : groundStageContinuousAt S δ) :
    groundStageRankBound R S δ δ := by
  intro E hδE x α hx hxα
  obtain ⟨i,hi,D,hiD,hxD⟩ := hcont E hδE x hx
  obtain ⟨b,_,hib,_⟩ := hF.2 i (hκ.1 δ hδ i hi)
  exact (hκ.member hδ).1 b (hc i b hi hib) α (hbound i b hib D hiD x α hxD hxα)

end Michael.Internal
