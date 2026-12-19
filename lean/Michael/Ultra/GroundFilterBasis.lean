module

public import Michael.Forcing.GroundWellOrderRecursion
public import Michael.Forcing.GroundHistories

/-!
# Adjoining a subset to an internal filter basis

The basis is nonempty, directed by reverse inclusion and omits the
empty set. At a step X of a well-order of the ground power set we
adjoin X if it meets every old basic set. Otherwise the old basis
already contains a subset of the relative complement of X. The step
is a total and single-valued formula even on malformed histories.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω B Q X f F : M}

/-- The predicate version can describe the union of a growing family
before forming the set that represents it. -/
structure groundBasis (Ω : M) (r : M → Prop) : Prop where
  inhabited : ∃ A, r A
  typed : ∀ A, r A → isSubset A Ω
  proper : ∀ A, r A → ∃ s, belongs s A
  refine : ∀ A D, r A → r D → ∃ E, r E ∧ isSubset E A ∧ isSubset E D

def groundFilterBasis (Ω B : M) : Prop := groundBasis Ω (fun A => belongs A B)

def groundFilterBasisF (Ω B : Fin n) : Code n :=
  let A := (Fin.last n).castSucc
  let D := Fin.last (n+1)
  let E := Fin.last (n+2)
  exQ (belongsF (Fin.last n) B.castSucc) ⊓
    (allQ (impQ (belongsF (Fin.last n) B.castSucc)
        (isSubsetF (Fin.last n) Ω.castSucc)) ⊓
    (allQ (impQ (belongsF (Fin.last n) B.castSucc) (exQ (belongsF D A))) ⊓
     allQ (allQ (impQ (belongsF A B.castSucc.castSucc) (impQ (belongsF D B.castSucc.castSucc)
       (exQ (belongsF E B.castSucc.castSucc.castSucc ⊓
         (isSubsetF E A.castSucc ⊓ isSubsetF E D.castSucc))))))))

theorem realize_groundFilterBasis (Ω B : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundFilterBasisF Ω B).Realize a v ↔ groundFilterBasis (v Ω) (v B) := by
  simp only [groundFilterBasisF,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_isSubset,
    Fin.snoc_last,Fin.snoc_castSucc]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.inhabited,h.typed,h.proper,h.refine⟩⟩

def groundAccumulated (B f A : M) : Prop :=
  belongs A B ∨ ∃ j F, graphAt f j F ∧ belongs A F

def groundAccumulatedF (B f A : Fin n) : Code n :=
  belongsF A B ⊔ exQ (exQ
    (graphAtF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
      belongsF A.castSucc.castSucc (Fin.last (n+1))))

theorem realize_groundAccumulated (B f A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundAccumulatedF B f A).Realize a v ↔ groundAccumulated (v B) (v f) (v A) := by
  simp only [groundAccumulatedF,groundAccumulated,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_sup,BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundCanAdjoin (B f X : M) : Prop :=
  ∀ A, groundAccumulated B f A → ∃ s, belongs s A ∧ belongs s X

def groundCanAdjoinF (B f X : Fin n) : Code n :=
  allQ (impQ (groundAccumulatedF B.castSucc f.castSucc (Fin.last n))
    (exQ (belongsF (Fin.last (n+1)) (Fin.last n).castSucc ⊓
      belongsF (Fin.last (n+1)) X.castSucc.castSucc)))

theorem realize_groundCanAdjoin (B f X : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCanAdjoinF B f X).Realize a v ↔ groundCanAdjoin (v B) (v f) (v X) := by
  simp only [groundCanAdjoinF,groundCanAdjoin,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_groundAccumulated,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

/-- Y contains a basic set, intersected with X if admissible. -/
def groundAdjoined (B f X Y : M) : Prop :=
  ∃ A, groundAccumulated B f A ∧
    ∀ s, belongs s A → (groundCanAdjoin B f X → belongs s X) → belongs s Y

def groundAdjoinedF (B f X Y : Fin n) : Code n :=
  let s := Fin.last (n+1)
  let l := fun k : Fin n => k.castSucc.castSucc
  exQ (groundAccumulatedF B.castSucc f.castSucc (Fin.last n) ⊓
    allQ (impQ (belongsF s (Fin.last n).castSucc)
      (impQ (impQ (groundCanAdjoinF (l B) (l f) (l X)) (belongsF s (l X))) (belongsF s (l Y)))))

theorem realize_groundAdjoined (B f X Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundAdjoinedF B f X Y).Realize a v ↔ groundAdjoined (v B) (v f) (v X) (v Y) := by
  simp only [groundAdjoinedF,groundAdjoined,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_groundAccumulated,realize_groundCanAdjoin,realize_belongs,Fin.snoc_last,
    Fin.snoc_castSucc]

def groundFilterStep (Q B X f F : M) : Prop :=
  ∀ Y, belongs Y F ↔ belongs Y Q ∧ groundAdjoined B f X Y

def groundFilterStepF (Q B X f F : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) F.castSucc) (belongsF (Fin.last n) Q.castSucc ⊓
    groundAdjoinedF B.castSucc f.castSucc X.castSucc (Fin.last n)))

theorem realize_groundFilterStep (Q B X f F : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundFilterStepF Q B X f F).Realize a v ↔
      groundFilterStep (v Q) (v B) (v X) (v f) (v F) := by
  simp only [groundFilterStepF,groundFilterStep,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_groundAdjoined,
    realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

theorem ground_filter_step [M ⊨ ZFC.theory] (Q B X f : M) : ∃! F, groundFilterStep Q B X f F := by
  obtain ⟨F,hF⟩ := ground_separate Q (groundAdjoinedF 0 1 2 3) ![B,f,X]
  simp only [realize_groundAdjoined] at hF
  have h : groundFilterStep Q B X f F := hF
  exact ⟨F,h,fun _ h' => extensionality fun Y => (h' Y).trans (h Y).symm⟩

theorem groundFilterStep.incl (h : groundFilterStep Q B X f F) {A : M}
    (ha : belongs A Q) (he : groundAccumulated B f A) : belongs A F :=
  (h A).mpr ⟨ha,A,he,fun _ hs _ => hs⟩

theorem groundFilterStep.basis [M ⊨ ZFC.theory] (h : groundFilterStep Q B X f F)
    (hq : powerSet Q Ω) (hb : groundBasis Ω (groundAccumulated B f)) :
    groundFilterBasis Ω F := by
  obtain ⟨A,hA⟩ := hb.inhabited
  refine ⟨⟨A,h.incl ((hq A).mpr (hb.typed A hA)) hA⟩,
    fun Y hy => (hq Y).mp ((h Y).mp hy).1,?_,?_⟩
  · intro Y hy
    obtain ⟨_,D,hD,hd⟩ := (h Y).mp hy
    by_cases hc : groundCanAdjoin B f X
    · obtain ⟨s,hs,hx⟩ := hc D hD
      exact ⟨s,hd s hs (fun _ => hx)⟩
    · obtain ⟨s,hs⟩ := hb.proper D hD
      exact ⟨s,hd s hs (fun hh => (hc hh).elim)⟩
  · intro Y Z hy hz
    obtain ⟨hyq,D,hD,hd⟩ := (h Y).mp hy
    obtain ⟨_,E,hE,he⟩ := (h Z).mp hz
    obtain ⟨G,hG,hgd,hge⟩ := hb.refine D E hD hE
    obtain ⟨W,hw⟩ := ground_separate Y (belongsF 1 0) ![Z]
    simp only [realize_belongs] at hw
    have hW : intersectionSet W Y Z := hw
    have hwy : isSubset W Y := fun s hs => ((hW s).mp hs).1
    refine ⟨W,(h W).mpr ⟨(hq W).mpr (fun s hs => (hq Y).mp hyq s (hwy s hs)),G,hG,?_⟩,
      hwy,fun s hs => ((hW s).mp hs).2⟩
    exact fun s hs hx => (hW s).mpr ⟨hd s (hgd s hs) hx,he s (hge s hs) hx⟩

theorem groundFilterStep.decide (h : groundFilterStep Q B X f F) (hq : powerSet Q Ω)
    (hb : groundBasis Ω (groundAccumulated B f)) (hx : belongs X Q)
    {Y : M} (hy : ∀ s, belongs s Y ↔ belongs s Ω ∧ ¬ belongs s X) :
    belongs X F ∨ belongs Y F := by
  by_cases hc : groundCanAdjoin B f X
  · obtain ⟨A,hA⟩ := hb.inhabited
    exact .inl ((h X).mpr ⟨hx,A,hA,fun _ _ h' => h' hc⟩)
  · unfold groundCanAdjoin at hc
    push Not at hc
    obtain ⟨A,hA,ha⟩ := hc
    exact .inr ((h Y).mpr ⟨(hq Y).mpr (fun s hs => ((hy s).mp hs).1),
      A,hA,fun s hs _ => (hy s).mpr ⟨hb.typed A hA s hs,ha s hs⟩⟩)

end Michael.Internal
