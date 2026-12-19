module

public import Michael.Forcing.GroundCoverRank

/-! # Internal images and enumerations with a prescribed index set -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundInverseDefault (f u i y : M) : Prop :=
  graphAt f y i ∨ ((¬∃ z, graphAt f z i) ∧ y = u)

def groundInverseDefaultF (f u i y : Fin n) : Code n :=
  graphAtF f y i ⊔ (notQ (exQ (graphAtF f.castSucc (Fin.last n) i.castSucc)) ⊓ sameF y u)

theorem realize_groundInverseDefault (f u i y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundInverseDefaultF f u i y).Realize e v ↔ groundInverseDefault (v f) (v u) (v i) (v y) := by
  simp only [groundInverseDefaultF,groundInverseDefault,exQ,notQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_not,BoundedFormula.realize_sup,
    BoundedFormula.realize_inf,realize_graphAt,realize_same,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {f A B X Y : M}

theorem groundGraphImage.embeds (h : groundGraphImage f X Y) (hf : functionGraph f A B)
    (hXA : isSubset X A) : embeds Y X := by
  have hon : functionOn f A := ⟨B,hf⟩
  obtain ⟨g,hg,_⟩ := hon.restrict hXA
  have hr : groundRange g Y := by
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,hxy⟩ := (h y).mp hy
      exact ⟨x,(hg.at_iff hon hx y).mpr hxy⟩
    · rintro ⟨x,hxy⟩
      exact (h y).mpr ⟨x,hg.1.domain hxy,hxy.mono hg.2⟩
  exact (hg.1.onto hr).reverse

theorem embeds.enumeration (h : embeds A B) (hne : ∃ u, belongs u A) :
    ∃ g, surjectiveGraph g B A := by
  obtain ⟨f,hf,hfi⟩ := h
  obtain ⟨u,hu⟩ := hne
  have hon : functionOn f A := ⟨B,hf⟩
  obtain ⟨g,hg,hg'⟩ := ground_definable_function B A (groundInverseDefaultF 0 1 2 3)
    ![f,u] (groundInverseDefault f u) (fun _ _ => realize_groundInverseDefault _ _ _ _ _ _)
    (fun i _ => by
      by_cases he : ∃ y, graphAt f y i
      · obtain ⟨y,hyi⟩ := he
        refine ⟨y,.inl hyi,?_⟩
        rintro z (hzi|⟨hn,_⟩)
        · exact hfi z y i ⟨hzi,hyi⟩
        · exact (hn ⟨y,hyi⟩).elim
      · refine ⟨u,.inr ⟨he,rfl⟩,?_⟩
        rintro z (hzi|⟨_,heq⟩)
        · exact (he ⟨z,hzi⟩).elim
        · exact heq)
    (fun i _ y hy => by
      rcases hy with hy | ⟨_,rfl⟩
      · exact hon.domain hy
      · exact hu)
  refine ⟨g,hg,fun y hy => ?_⟩
  obtain ⟨i,hi,hyi,_⟩ := hf.2 y hy
  exact ⟨i,hi,(hg' i hi y).mpr (.inl hyi)⟩

end Michael.Internal
