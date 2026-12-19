module

public import Michael.Forcing.GroundFinite
public import Michael.Forcing.GroundRegularGraphs

/-! # Bounds for finite sets and their images in the ground model -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundFinitePullback (E f i y : M) : Prop :=
  (∃ x, graphAt E x i ∧ graphAt f x y) ∨
    ((¬∃ x, graphAt E x i) ∧ isEmptySet y)

def groundFinitePullbackF (E f i y : Fin n) : Code n :=
  exQ (graphAtF E.castSucc (Fin.last n) i.castSucc ⊓
    graphAtF f.castSucc (Fin.last n) y.castSucc) ⊔
  (notQ (exQ (graphAtF E.castSucc (Fin.last n) i.castSucc)) ⊓ isEmptySetF y)

theorem realize_groundFinitePullback (E f i y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFinitePullbackF E f i y).Realize e v ↔
      groundFinitePullback (v E) (v f) (v i) (v y) := by
  simp only [groundFinitePullbackF,groundFinitePullback,exQ,notQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_not,BoundedFormula.realize_inf,BoundedFormula.realize_sup,
    realize_graphAt,realize_isEmptySet,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w A B D f : M}

theorem groundFinite.values_bounded (hw : omegaSet w) (ha : groundFinite A w)
    (hf : functionGraph f A w) : ∃ k, belongs k w ∧ groundValuesBound f A k := by
  obtain ⟨i,hi,E,hE,hEi⟩ := ha
  have domain (x j : M) (h : graphAt E x j) : belongs x A :=
    functionOn.domain (f := E) (A := A) ⟨i,hE⟩ h
  obtain ⟨e,hew,he⟩ := hw.1.1
  obtain ⟨g,hg,hg'⟩ := ground_definable_function i w (groundFinitePullbackF 0 1 2 3)
    ![E,f] (groundFinitePullback E f) (fun _ _ => realize_groundFinitePullback _ _ _ _ _ _)
    (fun j _ => by
      by_cases h : ∃ x, graphAt E x j
      · obtain ⟨x,hx⟩ := h
        obtain ⟨y,_,hy,hu⟩ := hf.2 x (domain x j hx)
        refine ⟨y,.inl ⟨x,hx,hy⟩,?_⟩
        rintro y' (⟨x',hx',hy'⟩|⟨hne,_⟩)
        · exact hu y' (hEi x' x j ⟨hx',hx⟩ ▸ hy')
        · exact (hne ⟨x,hx⟩).elim
      · refine ⟨e,.inr ⟨h,he⟩,?_⟩
        rintro y (⟨x,hx,_⟩|⟨_,hy⟩)
        · exact (h ⟨x,hx⟩).elim
        · exact hy.unique he)
    (fun j _ y hy => by
      rcases hy with ⟨x,hx,hy⟩ | ⟨_,hy⟩
      · exact hf.value (domain x j hx) hy
      · exact (he.unique hy) ▸ hew)
  obtain ⟨k,hk,hbound⟩ := hw.finite_values_bounded hi hg
  refine ⟨k,hk,fun x y hx hxy => ?_⟩
  obtain ⟨j,hj,hxj,_⟩ := hE.2 x hx
  exact hbound j y hj ((hg' j hj y).mpr (.inl ⟨x,hxj,hxy⟩))

theorem groundFinite.bounded (hw : omegaSet w) (ha : groundFinite A w)
    (hAw : isSubset A w) : ∃ k, belongs k w ∧ isSubset A k := by
  obtain ⟨f,hf,hf'⟩ := ground_definable_function A w (sameF 0 1)
    (default : Fin 0 → M) Eq (fun _ _ => realize_same _ _ _ _)
    (fun x _ => ⟨x,rfl,fun _ h => h.symm⟩) (fun x hx y he => he ▸ hAw x hx)
  obtain ⟨k,hk,hb⟩ := ha.values_bounded hw hf
  exact ⟨k,hk,fun x hx => hb x x hx ((hf' x hx x).mpr rfl)⟩

theorem groundFinite_iff_bounded (hw : omegaSet w) (hAw : isSubset A w) :
    groundFinite A w ↔ ∃ k, belongs k w ∧ isSubset A k := by
  refine ⟨fun h => h.bounded hw hAw,?_⟩
  rintro ⟨k,hk,hAk⟩
  exact ⟨k,hk,embeds.subset hAk⟩

theorem omegaSet.not_finite (hw : omegaSet w) : ¬groundFinite w w := by
  intro h
  obtain ⟨k,hk,hbound⟩ := h.bounded hw (fun _ hx => hx)
  exact ground_not_self k (hbound k hk)

theorem groundFinite.union_omega (hw : omegaSet w) (ha : groundFinite A w)
    (hb : groundFinite B w) (hAw : isSubset A w) (hBw : isSubset B w)
    (hD : ∀ x, belongs x D → belongs x A ∨ belongs x B) : groundFinite D w := by
  obtain ⟨a,haw,hAa⟩ := ha.bounded hw hAw
  obtain ⟨b,hbw,hBb⟩ := hb.bounded hw hBw
  obtain ⟨k,hkw,hak,hbk⟩ := hw.bound_step haw hbw
  refine ⟨k,hkw,embeds.subset (fun x hx => ?_)⟩
  rcases hD x hx with hx | hx
  · exact hak x (hAa x hx)
  · exact (hw.member_ordinal hkw).1 b hbk x (hBb x hx)

end Michael.Internal
