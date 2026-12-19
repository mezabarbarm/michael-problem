module

public import Michael.Forcing.OrdinalCardinals
public import Michael.Forcing.CheckedSets

/-! A first-order formulation of preserved initial ordinals. -/

@[expose] public section

open Cardinal BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

variable {M : Type*} [language.Structure M] {n : ℕ}

def transitiveSet (X : M) : Prop :=
  ∀ x,belongs x X → ∀ y,belongs y x → belongs y X

def transitiveSetF (X : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) X.castSucc)
    (allQ (impQ (belongsF (Fin.last (n+1)) (Fin.last n).castSucc)
      (belongsF (Fin.last (n+1)) X.castSucc.castSucc))))

theorem realize_transitiveSet (X : Fin n) (a : Empty → M) (v : Fin n → M) :
    (transitiveSetF X).Realize a v ↔ transitiveSet (v X) := by
  simp only [transitiveSetF,transitiveSet,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

/-- The usual hereditary transitivity definition of a von Neumann ordinal in ZFC. -/
def ordinalSet (X : M) : Prop :=
  transitiveSet X ∧ ∀ x,belongs x X → transitiveSet x

def ordinalSetF (X : Fin n) : Code n :=
  transitiveSetF X ⊓ allQ (impQ (belongsF (Fin.last n) X.castSucc)
    (transitiveSetF (Fin.last n)))

theorem realize_ordinalSet (X : Fin n) (a : Empty → M) (v : Fin n → M) :
    (ordinalSetF X).Realize a v ↔ ordinalSet (v X) := by
  simp only [ordinalSetF,ordinalSet,allQ,impQ,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs,
    realize_transitiveSet,Fin.snoc_last,Fin.snoc_castSucc]

/-- An ordinal admitting no surjection from a smaller ordinal. -/
def cardinalSet (X : M) : Prop :=
  ordinalSet X ∧ ∀ x,belongs x X → ∀ f,¬ surjectiveGraph f x X

def cardinalSetF (X : Fin n) : Code n :=
  ordinalSetF X ⊓ allQ (impQ (belongsF (Fin.last n) X.castSucc)
    (allQ (notQ (surjectiveGraphF (Fin.last (n+1)) (Fin.last n).castSucc
      X.castSucc.castSucc))))

theorem realize_cardinalSet (X : Fin n) (a : Empty → M) (v : Fin n → M) :
    (cardinalSetF X).Realize a v ↔ cardinalSet (v X) := by
  simp only [cardinalSetF,cardinalSet,allQ,impQ,notQ,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    realize_belongs,realize_ordinalSet,realize_surjectiveGraph,Fin.snoc_last,Fin.snoc_castSucc]

end Michael.Internal

namespace Michael.Forcing

open Michael.Internal
universe u
variable {C P : Type u} [CompleteBooleanAlgebra C] [Preorder P]

noncomputable def transitiveValue (X : BVSet.{u,u} C) : C :=
  truth (transitiveSetF (0 : Fin 1)) (fun e : Empty => nomatch e) ![X]

theorem transitiveValue_quotient (J : Order.Ideal C) [J.IsPrime] (X : BVSet.{u,u} C) :
    transitiveSet (quotientName J X) ↔ transitiveValue X ∉ J := by
  simpa only [transitiveValue,realize_transitiveSet,Function.comp_apply,Matrix.cons_val_zero]
    using realize_iff_accepted J (transitiveSetF (0 : Fin 1))
      (fun e : Empty => nomatch e) ![X]

theorem transitiveValue_extensional : Extensional (transitiveValue (C := C)) := by
  intro X Y
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨hXY,hX⟩ := (accepted_inf J).mp hr
  apply (transitiveValue_quotient J Y).mp
  rw [← (quotientName_eq J X Y).mpr hXY]
  exact (transitiveValue_quotient J X).mpr hX

theorem checked_ordinal_transitivity (η : Ordinal.{u}) (x y : BVSet.{u,u} C) :
    (x ∈ᴮ check η.toPSet) ⊓ (y ∈ᴮ x) ≤ (y ∈ᴮ check η.toPSet) := by
  conv_lhs => arg 1; rw [Ordinal.toPSet,check_mk,mem_mk]
  simp only [top_inf_eq,iSup_inf_eq]
  apply iSup_le
  intro α
  exact (mem_congr_right x (check (α : Ordinal.{u}).toPSet) y).trans
    (mem_checked_ordinal_mono α.toOrd.property.le y)

theorem checked_ordinal_transitiveValue (η : Ordinal.{u}) :
    transitiveValue (check (𝔹 := C) η.toPSet) = ⊤ := by
  apply top_unique
  apply (forces_iff_prime _ _).mpr
  intro J hJ _
  apply (transitiveValue_quotient J _).mp
  intro x hx y hy
  obtain ⟨x,rfl⟩ := quotientName_surjective J x
  obtain ⟨y,rfl⟩ := quotientName_surjective J y
  apply (belongs_quotientName J y _).mpr
  exact fun h => accepted_meet J ((belongs_quotientName J x _).mp hx)
    ((belongs_quotientName J y x).mp hy)
    (J.lower (checked_ordinal_transitivity η x y) h)

theorem checked_member_transitiveValue (η : Ordinal.{u}) (x : BVSet.{u,u} C) :
    (x ∈ᴮ check η.toPSet) ≤ transitiveValue x := by
  rw [Ordinal.toPSet,check_mk,mem_mk]
  simp only [top_inf_eq]
  apply iSup_le
  intro α
  have h := transitiveValue_extensional (check (α : Ordinal.{u}).toPSet) x
  rwa [bvEq_symm,checked_ordinal_transitiveValue,inf_top_eq] at h

theorem checked_ordinal_quotient (η : Ordinal.{u})
    (J : Order.Ideal C) [J.IsPrime] : ordinalSet (ground J η.toPSet) := by
  refine ⟨(transitiveValue_quotient J _).mpr ?_,?_⟩
  · rw [checked_ordinal_transitiveValue]
    exact (inferInstance : J.IsPrime).toIsProper.top_notMem
  intro x hx
  obtain ⟨x,rfl⟩ := quotientName_surjective J x
  apply (transitiveValue_quotient J x).mpr
  exact fun h => ((belongs_quotientName J x _).mp hx)
    (J.lower (checked_member_transitiveValue η x) h)

theorem proper_chain_cardinal_quotient
    (hp : Proper P) (hc : ChainCondition P (Order.succ (ℵ₁ : Cardinal.{u})))
    (κ : Cardinal.{u}) (J : Order.Ideal (Completion P)) [J.IsPrime] :
    cardinalSet (ground J κ.ord.toPSet) :=
  ⟨checked_ordinal_quotient κ.ord J,fun α hα f =>
    proper_chain_internal_ordinal_no_surjection hp hc κ J α f hα⟩

noncomputable def cardinalValue (X : BVSet.{u,u} C) : C :=
  truth (cardinalSetF (0 : Fin 1)) (fun e : Empty => nomatch e) ![X]

theorem cardinalValue_quotient (J : Order.Ideal C) [J.IsPrime] (X : BVSet.{u,u} C) :
    cardinalSet (quotientName J X) ↔ cardinalValue X ∉ J := by
  simpa only [cardinalValue,realize_cardinalSet,Function.comp_apply,Matrix.cons_val_zero]
    using realize_iff_accepted J (cardinalSetF (0 : Fin 1))
      (fun e : Empty => nomatch e) ![X]

theorem proper_chain_forces_cardinal
    (hp : Proper P) (hc : ChainCondition P (Order.succ ℵ₁)) (κ : Cardinal.{u}) :
    cardinalValue (check (𝔹 := Completion P) κ.ord.toPSet) = ⊤ := by
  apply top_unique
  apply (forces_iff_prime _ _).mpr
  intro J hJ _
  exact (cardinalValue_quotient J _).mp (proper_chain_cardinal_quotient hp hc κ J)

end Michael.Forcing
