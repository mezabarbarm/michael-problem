module

public import Michael.Forcing.GroundModel
import all BooleanValuedAnalysis.SetTheory.ZF.Infinity

/-!
# Internal induction for the construction of checked names

The natural numbers of a ground model need not be externally standard.
Induction is restricted to predicates defined by a formula with parameters.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [hz : M ⊨ ZFC.theory] {n : ℕ}

theorem ground_inductive (M : Type u) [language.Structure M] [h : M ⊨ ZFC.theory] :
    ∃ A : M, inductiveSet A := by
  have hi := h.realize_of_mem ZF.infinity (ZFC.IsAxiom.zf .infinity)
  change (exQ (exQ (isEmptySetF (Fin.last 1) ⊓ belongsF (Fin.last 1) (Fin.last 0).castSucc) ⊓
    allQ (impQ (belongsF (Fin.last 1) (Fin.last 0).castSucc)
      (exQ (belongsF (Fin.last 2) (Fin.last 0).castSucc.castSucc ⊓
        isSuccessorF (Fin.last 1).castSucc (Fin.last 2)))))).Realize
        (default : Empty → M) (default : Fin 0 → M) at hi
  simp only [allQ, exQ, impQ, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, realize_belongs, realize_isEmptySet,
    realize_isSuccessor, Fin.snoc_last, Fin.snoc_castSucc] at hi
  obtain ⟨A,⟨e,he,hea⟩,hs⟩ := hi
  exact ⟨A,⟨e,hea,he⟩,hs⟩

theorem isEmptySet.unique {x y : M} (hx : isEmptySet x) (hy : isEmptySet y) : x = y :=
  extensionality fun z => iff_of_false (hx z) (hy z)

theorem isSuccessor.unique {x y z : M} (hy : isSuccessor x y) (hz : isSuccessor x z) : y = z :=
  extensionality fun t => (hy t).trans (hz t).symm

theorem ground_omega (M : Type u) [language.Structure M] [M ⊨ ZFC.theory] :
    ∃ w : M, omegaSet w := by
  obtain ⟨A,⟨e,hea,he⟩,hs⟩ := ground_inductive M
  obtain ⟨w,hw⟩ := ground_separate A
    (allQ (impQ (inductiveSetF 1) (belongsF 0 1))) (default : Fin 0 → M)
  simp only [allQ, impQ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_inductiveSet, realize_belongs] at hw
  have hw' : ∀ x, belongs x w ↔ belongs x A ∧ ∀ B, inductiveSet B → belongs x B := hw
  refine ⟨w,⟨⟨e,(hw' e).mpr ⟨hea,?_⟩,he⟩,?_⟩,fun B hb x hx => ((hw' x).mp hx).2 B hb⟩
  · rintro B ⟨⟨b,hb,hb'⟩,_⟩
    exact (hb'.unique he) ▸ hb
  · intro x hx
    obtain ⟨hxa,hxb⟩ := (hw' x).mp hx
    obtain ⟨y,hy,hy'⟩ := hs x hxa
    refine ⟨y,(hw' y).mpr ⟨hy,?_⟩,hy'⟩
    intro B hb
    obtain ⟨z,hz,hz'⟩ := hb.2 x (hxb B hb)
    exact (hz'.unique hy') ▸ hz

theorem ground_omega_induction {w : M} (hw : omegaSet w) (φ : Code (n+1)) (v : Fin n → M)
    (he : ∀ x, isEmptySet x → φ.Realize default (Fin.snoc v x))
    (hs : ∀ x, belongs x w → φ.Realize default (Fin.snoc v x) →
      ∀ y, isSuccessor x y → φ.Realize default (Fin.snoc v y)) :
    ∀ x, belongs x w → φ.Realize default (Fin.snoc v x) := by
  obtain ⟨D,hD⟩ := ground_separate w φ v
  have hi : inductiveSet D := by
    obtain ⟨e,hew,he'⟩ := hw.1.1
    refine ⟨⟨e,(hD e).mpr ⟨hew,he e he'⟩,he'⟩,?_⟩
    intro x hx
    obtain ⟨hxw,hx'⟩ := (hD x).mp hx
    obtain ⟨y,hy,hy'⟩ := hw.1.2 x hxw
    exact ⟨y,(hD y).mpr ⟨hy,hs x hxw hx' y hy'⟩,hy'⟩
  exact fun x hx => ((hD x).mp (hw.2 D hi x hx)).2

end Michael.Internal
