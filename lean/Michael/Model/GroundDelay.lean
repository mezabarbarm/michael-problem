module

public import Michael.Ultra.GroundWindows
public import Michael.Forcing.GroundRankCut

/-! # Internal gap predicates and witnesses to failure of a rank delay -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundBairePlus (w q : M) : Prop :=
  functionGraph q w w ∧ ∀ i j, graphAt q i j → isSubset i j

def groundBairePlusF (w q : Fin n) : Code n :=
  functionGraphF q w w ⊓ allQ (allQ (impQ (graphAtF q.castSucc.castSucc
    (Fin.last n).castSucc (Fin.last (n+1)))
    (isSubsetF (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundBairePlus (w q : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBairePlusF w q).Realize e v ↔ groundBairePlus (v w) (v q) := by
  simp only [groundBairePlusF,groundBairePlus,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_functionGraph,
    realize_graphAt,realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

def groundGap (w x a q : M) : Prop :=
  ∀ N, belongs N w → groundWindow w x a q N

def groundGapF (w x a q : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) w.castSucc)
    (groundWindowF w.castSucc x.castSucc a.castSucc q.castSucc (Fin.last n)))

theorem realize_groundGap (w x a q : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundGapF w x a q).Realize e v ↔ groundGap (v w) (v x) (v a) (v q) := by
  simp only [groundGapF,groundGap,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_groundWindow,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRankWindow (R B w a q i : M) : Prop :=
  ∀ x, belongs x B → groundUltraMono x → groundGap w x a q →
    ∀ β, graphAt R x β → belongs β i

def groundRankWindowF (R B w a q i : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let x := (Fin.last n).castSucc
  let β := Fin.last (n+1)
  allQ (impQ (belongsF (Fin.last n) B.castSucc)
    (impQ (groundUltraMonoF (Fin.last n))
      (impQ (groundGapF w.castSucc (Fin.last n) a.castSucc q.castSucc)
        (allQ (impQ (graphAtF (l R) x β) (belongsF β (l i)))))))

theorem realize_groundRankWindow (R B w a q i : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRankWindowF R B w a q i).Realize e v ↔
      groundRankWindow (v R) (v B) (v w) (v a) (v q) (v i) := by
  simp only [groundRankWindowF,groundRankWindow,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_graphAt,realize_groundUltraMono,
    realize_groundGap,Fin.snoc_last,Fin.snoc_castSucc]

def groundDelay (R B w κ a : M) : Prop :=
  ∃ i, belongs i κ ∧ ∃ q, groundBairePlus w q ∧ groundRankWindow R B w a q i

def groundDelayF (R B w κ a : Fin n) : Code n :=
  exQ (belongsF (Fin.last n) κ.castSucc ⊓ exQ
    (groundBairePlusF w.castSucc.castSucc (Fin.last (n+1)) ⊓
      groundRankWindowF R.castSucc.castSucc B.castSucc.castSucc w.castSucc.castSucc
        a.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc))

theorem realize_groundDelay (R B w κ a : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundDelayF R B w κ a).Realize e v ↔ groundDelay (v R) (v B) (v w) (v κ) (v a) := by
  simp only [groundDelayF,groundDelay,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_groundBairePlus,
    realize_groundRankWindow,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {R B w κ a q i x : M}

theorem groundEventuallyLE.gap (h : groundEventuallyLE x a w) (hw : omegaSet w)
    (hx : functionGraph x w w) (hq : functionGraph q w w) : groundGap w x a q :=
  fun _ hN => h.window hw hx hq hN

theorem groundDelay.failure (h : ¬groundDelay R B w κ a)
    (hr : functionGraph R B κ) (hκ : ordinalSet κ)
    (hq : groundBairePlus w q) (hi : belongs i κ) :
    ∃ x, belongs x B ∧ groundUltraMono x ∧ groundGap w x a q ∧
      ∃ β, graphAt R x β ∧ isSubset i β := by
  classical
  have hn : ¬groundRankWindow R B w a q i := fun e => h ⟨i,hi,q,hq,e⟩
  simp only [groundRankWindow,not_forall,not_imp] at hn
  obtain ⟨x,hx,hm,hgap,β,hxβ,hβi⟩ := hn
  refine ⟨x,hx,hm,hgap,β,hxβ,?_⟩
  rcases ground_ordinal_compare (hκ.member hi) (hκ.member (hr.value hx hxβ)) with he | he | he
  · exact (hκ.member (hr.value hx hxβ)).1 i he
  · exact he ▸ (fun _ h => h)
  · exact (hβi he).elim

theorem groundRankCofinal.witnesses (hc : groundRankCofinal R B κ) :
    ∃ F, functionGraph F κ B ∧ ∀ i x, graphAt F i x →
      ∃ β, graphAt R x β ∧ belongs i β := by
  let φ : Code 4 := belongsF 3 0 ⊓ exQ (graphAtF 1 3 4 ⊓ belongsF 2 4)
  obtain ⟨F,hF,he⟩ := ground_uniformize κ φ ![B,R] (by
    intro i hi
    obtain ⟨x,hx,β,hxβ,hiβ⟩ := hc i hi
    refine ⟨x,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt]
    exact ⟨hx,β,hxβ,hiβ⟩)
  have he' (i x : M) (hix : graphAt F i x) : belongs x B ∧
      ∃ β, graphAt R x β ∧ belongs i β := by
    have h := he i x hix
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt] at h
    exact h
  exact ⟨F,hF.bounded_by (fun i x h => (he' i x h).1),fun i x h => (he' i x h).2⟩

end Michael.Internal
