module

public import Michael.Forcing.InjectionCover
public import Michael.Forcing.Omega
public import Michael.First.Graph

/-! Literal finiteness of weighted families with a fixed finite index set. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

variable {M : Type*} [language.Structure M] {n : ℕ}

def finiteSet (X w : M) : Prop := ∃ k,belongs k w ∧ embeds X k

def finiteSetF (X w : Fin n) : Code n :=
  exQ ((belongsF (Fin.last n) w.castSucc) ⊓ (embedsF X.castSucc (Fin.last n)))

theorem realize_finiteSet (X w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (finiteSetF X w).Realize a v ↔ finiteSet (v X) (v w) := by
  simp only [finiteSetF,finiteSet,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_embeds,Fin.snoc_last,Fin.snoc_castSucc]

end Michael.Internal

namespace Michael.Forcing

open Michael.Internal

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def finiteValue (X : BVSet.{0,0} C) : C :=
  truth (finiteSetF (0 : Fin 2) 1) (fun e : Empty => nomatch e) ![X,BVSet.omega]

theorem finiteValue_quotient (J : Order.Ideal C) [J.IsPrime] (X : BVSet.{0,0} C) :
    finiteSet (quotientName J X) (quotientName J BVSet.omega) ↔ finiteValue X ∉ J := by
  have h := realize_iff_accepted J (finiteSetF (0 : Fin 2) 1)
    (fun e : Empty => nomatch e) ![X,BVSet.omega]
  simpa [realize_finiteSet,finiteValue] using h

theorem finiteValue_extensional : Extensional (finiteValue (C := C)) := by
  intro X Y
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨he,hf⟩ := (accepted_inf J).mp hr
  apply (finiteValue_quotient J Y).mp
  rw [← (quotientName_eq J X Y).mpr he]
  exact (finiteValue_quotient J X).mpr hf

theorem finite_family_embeds (N : ℕ) (a : Fin N → BVSet.{0,0} C) (w : Fin N → C) :
    embedsValue (BVSet.mk (Fin N) a w) (check (N : Ordinal.{0}).toPSet) = ⊤ := by
  apply top_unique
  apply Injection.embed a _ (fun i => check (i.val : Ordinal.{0}).toPSet)
    (check (N : Ordinal.{0}).toPSet) ⊤
  · intro x
    rw [top_inf_eq,mem_mk]
    exact iSup_mono fun _ => inf_le_right
  · intro i
    exact (check_mem_top_of_mem (Ordinal.mem_toPSet_iff.mpr
      ⟨(i.val : Ordinal.{0}),by exact_mod_cast i.isLt,PSet.Equiv.refl _⟩)).ge
  · intro i j hij
    have h : i.val ≠ j.val := fun e => hij (Fin.ext e)
    rw [Michael.First.nat_eq_bot h,compl_bot]

theorem finite_family (N : ℕ) (a : Fin N → BVSet.{0,0} C) (w : Fin N → C) :
    finiteValue (BVSet.mk (Fin N) a w) = ⊤ := by
  apply top_unique
  apply (forces_iff_prime _ _).mpr
  intro J hJ _
  apply (finiteValue_quotient J _).mp
  refine ⟨quotientName J (check (N : Ordinal.{0}).toPSet),?_,?_⟩
  · rw [belongs_quotientName,checked_nat_mem_omega]
    exact hJ.toIsProper.top_notMem
  · rw [embedsValue_quotient,finite_family_embeds]
    exact hJ.toIsProper.top_notMem

end Michael.Forcing
