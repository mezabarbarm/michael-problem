module

public import Michael.Forcing.GroundWellOrderRecursion
public import Michael.Forcing.GroundEmbeddings
public import Michael.Forcing.GroundModelOrdinals

/-!
# Internal order types

Map each point to the set of all values at earlier points. The resulting
graph, its range and the order isomorphism all live in the given model.
Transitivity of the relation gives hereditary transitivity of the range.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {A R f Y i y : M}

def groundRange (f Y : M) : Prop :=
  ∀ y, belongs y Y ↔ ∃ x, graphAt f x y

def groundRangeF (f Y : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) Y.castSucc)
    (exQ (graphAtF f.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)))

theorem realize_groundRange (f Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRangeF f Y).Realize a v ↔ groundRange (v f) (v Y) := by
  simp only [groundRangeF, groundRange, allQ, exQ, iffQ,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    realize_graphAt, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

/-- An isomorphism to the membership order on an ordinal of the structure. -/
structure groundCollapse (A R Y f : M) : Prop where
  ordinal : ordinalSet Y
  onto : surjectiveGraph f A Y
  inj : injectiveGraph f A Y
  order : ∀ i j x y, graphAt f i x → graphAt f j y → (graphAt R i j ↔ belongs x y)

variable [M ⊨ ZFC.theory]

theorem functionOn.range (hf : functionOn f A) : ∃! Y, groundRange f Y := by
  obtain ⟨B,hb⟩ := hf
  obtain ⟨D,hD⟩ := ground_separate B (exQ (graphAtF 0 2 1)) ![f]
  simp only [exQ,BoundedFormula.realize_ex,realize_graphAt] at hD
  have hd : groundRange f D := by
    intro y
    refine (hD y).trans ⟨And.right, fun h => ⟨?_,h⟩⟩
    obtain ⟨x,hx⟩ := h
    exact hb.value (functionOn.domain (f := f) (A := A) ⟨_,hb⟩ hx) hx
  exact ⟨D,hd,fun E he => extensionality fun j => (he j).trans (hd j).symm⟩

theorem functionOn.onto (hf : functionOn f A) (hY : groundRange f Y) :
    surjectiveGraph f A Y := by
  have pre {i y : M} (e : graphAt f i y) : belongs i A := hf.domain e
  obtain ⟨B,hb⟩ := hf
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,hi,y,_,he⟩ := hb.1 p hp
    exact ⟨i,hi,y,(hY _).mpr ⟨i,p,hp,he⟩,he⟩
  · intro i hi
    obtain ⟨y,_,he,hu⟩ := hb.2 i hi
    exact ⟨y,(hY _).mpr ⟨i,he⟩,he,hu⟩
  · intro y hy
    obtain ⟨i,hi⟩ := (hY y).mp hy
    exact ⟨i,pre hi,hi⟩

private theorem collapse_eq (h : groundWellOrder A R) :
    ∃ f, functionOn f A ∧ ∀ i y, graphAt f i y →
      ∀ z, belongs z y ↔ ∃ j, graphAt R j i ∧ graphAt f j z := by
  let φ : Code 3 := groundRangeF 1 2
  let v : Fin 0 → M := default
  have hφ (i g y : M) : groundStep φ v i g y ↔ groundRange g y :=
    realize_groundRange _ _ _ _
  obtain ⟨f,⟨hf,he⟩,_⟩ := ground_wellOrder_recursion A R h φ v (by
    intro i _ D g _ hg
    simp only [hφ]
    exact hg.range)
  refine ⟨f,hf,fun i y hiy z => ?_⟩
  obtain ⟨D,g,hd,hg,hs,hr⟩ := he _ _ hiy
  rw [(hφ i g y).mp hr z]
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,(hd j).mp (hg.domain hj),?_⟩
    obtain ⟨p,hp,hpair⟩ := hj
    exact ⟨p,hs _ hp,hpair⟩
  · rintro ⟨j,hji,hj⟩
    obtain ⟨_,hg⟩ := hg
    obtain ⟨w,_,hw,_⟩ := hg.2 j ((hd j).mpr hji)
    have hw' : graphAt f j w := by
      obtain ⟨p,hp,hpair⟩ := hw
      exact ⟨p,hs _ hp,hpair⟩
    obtain ⟨_,hf⟩ := hf
    exact ⟨j,(hf.single (h.1 _ _ hji).1 hw' hj) ▸ hw⟩

/-- The order type and an isomorphism exist in the original structure. -/
theorem groundWellOrder.collapse (h : groundWellOrder A R) :
    ∃ Y f, groundCollapse A R Y f := by
  obtain ⟨f,hf,he⟩ := collapse_eq h
  obtain ⟨Y,hY,_⟩ := hf.range
  have onto := hf.onto hY
  have inj : injectiveGraph f A Y := by
    refine ⟨onto.1,?_⟩
    rintro i j x ⟨hi,hj⟩
    rcases h.total (hf.domain hi) (hf.domain hj) with e | e | e
    · exact e
    · exact (ground_not_self x ((he j x hj x).mpr ⟨i,e,hi⟩)).elim
    · exact (ground_not_self x ((he i x hi x).mpr ⟨j,e,hj⟩)).elim
  refine ⟨Y,f,⟨⟨?_,?_⟩,onto,inj,?_⟩⟩
  · intro x hx y hy
    obtain ⟨i,hi⟩ := (hY _).mp hx
    obtain ⟨j,_,hj⟩ := (he i x hi y).mp hy
    exact (hY _).mpr ⟨j,hj⟩
  · intro x hx y hy z hz
    obtain ⟨i,hi⟩ := (hY _).mp hx
    obtain ⟨j,hji,hj⟩ := (he i x hi y).mp hy
    obtain ⟨k,hkj,hk⟩ := (he j y hj z).mp hz
    exact (he i x hi z).mpr ⟨k,h.2.2.1 k j i hkj hji,hk⟩
  · intro i j x y hi hj
    refine ⟨fun e => (he j y hj x).mpr ⟨i,e,hi⟩,fun e => ?_⟩
    obtain ⟨k,hkj,hk⟩ := (he j y hj x).mp e
    exact inj.2 _ _ _ ⟨hk,hi⟩ ▸ hkj

/-- Every ground set admits an internal bijection onto an ordinal. -/
theorem ground_ordinal_bijection (A : M) :
    ∃ Y f, ordinalSet Y ∧ surjectiveGraph f A Y ∧ injectiveGraph f A Y := by
  obtain ⟨R,hR⟩ := ground_wellOrder A
  obtain ⟨Y,f,h⟩ := hR.collapse
  exact ⟨Y,f,h.ordinal,h.onto,h.inj⟩

end Michael.Internal
