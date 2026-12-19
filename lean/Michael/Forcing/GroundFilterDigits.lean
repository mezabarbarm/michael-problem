module

public import Michael.Forcing.GroundFilterCompact

/-! # The real selected coordinatewise by an internal ultrafilter -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundChosenDigit (U i a : M) : Prop :=
  ∃ D, belongs D U ∧ ∀ g, belongs g D → graphAt g i a

def groundChosenDigitF (U i a : Fin n) : Code n :=
  exQ (belongsF (Fin.last n) U.castSucc ⊓ allQ
    (impQ (belongsF (Fin.last (n+1)) (Fin.last n).castSucc)
      (graphAtF (Fin.last (n+1)) i.castSucc.castSucc a.castSucc.castSucc)))

theorem realize_groundChosenDigit (U i a : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundChosenDigitF U i a).Realize e v ↔ groundChosenDigit (v U) (v i) (v a) := by
  simp only [groundChosenDigitF,groundChosenDigit,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundCoordinateFinite (K w : M) : Prop :=
  ∀ i, belongs i w → ∃ A, groundFinite A w ∧
    ∀ g, belongs g K → ∀ a, graphAt g i a → belongs a A

def groundCoordinateFiniteF (K w : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) w.castSucc)
    (exQ (groundFiniteF (Fin.last (n+1)) w.castSucc.castSucc ⊓ allQ
      (impQ (belongsF (Fin.last (n+2)) K.castSucc.castSucc.castSucc)
        (allQ (impQ (graphAtF (Fin.last (n+2)).castSucc
          (Fin.last n).castSucc.castSucc.castSucc (Fin.last (n+3)))
          (belongsF (Fin.last (n+3)) (Fin.last (n+1)).castSucc.castSucc)))))))

theorem realize_groundCoordinateFinite (K w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundCoordinateFiniteF K w).Realize e v ↔ groundCoordinateFinite (v K) (v w) := by
  simp only [groundCoordinateFiniteF,groundCoordinateFinite,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundFinite,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {K U w i a b : M}

theorem ultrafilterOn.chosenDigit_unique (hu : ultrafilterOn K U)
    (hK : ∀ g, belongs g K → functionGraph g w w) (hi : belongs i w)
    (ha : groundChosenDigit U i a) (hb : groundChosenDigit U i b) : a = b := by
  obtain ⟨A,hAU,hA⟩ := ha
  obtain ⟨B,hBU,hB⟩ := hb
  obtain ⟨D,hDU,hD⟩ := hu.intersection A B hAU hBU
  obtain ⟨g,hg⟩ := hu.nonempty hDU
  obtain ⟨hgA,hgB⟩ := (hD g).mp hg
  exact (hK g (hu.typed D hDU g hg)).single hi (hA g hgA) (hB g hgB)

theorem ultrafilterOn.chosenDigit_value (hu : ultrafilterOn K U)
    (hK : ∀ g, belongs g K → functionGraph g w w) (hi : belongs i w)
    (ha : groundChosenDigit U i a) : belongs a w := by
  obtain ⟨D,hDU,hD⟩ := ha
  obtain ⟨g,hg⟩ := hu.nonempty hDU
  exact (hK g (hu.typed D hDU g hg)).value hi (hD g hg)

theorem ultrafilterOn.chosenDigit_exists (hu : ultrafilterOn K U) (hw : omegaSet w)
    (hK : ∀ g, belongs g K → functionGraph g w w)
    (hfinite : groundCoordinateFinite K w) (hi : belongs i w) :
    ∃! a, groundChosenDigit U i a := by
  obtain ⟨A,hAf,hA⟩ := hfinite i hi
  obtain ⟨E,hE,hE'⟩ := ground_definable_function K A (graphAtF 1 0 2) ![i]
    (fun g a => graphAt g i a) (fun _ _ => realize_graphAt _ _ _ _ _)
    (fun g hg => by
      obtain ⟨a,_,ha,hu⟩ := (hK g hg).2 i hi
      exact ⟨a,ha,hu⟩) (fun g hg a hga => hA g hg a hga)
  obtain ⟨a,_,D,hDU,hD⟩ := hu.finite_fiber hw hAf hE
  have chosen : groundChosenDigit U i a := ⟨D,hDU,fun g hg =>
    (hE' g (hu.typed D hDU g hg) a).mp ((hD g).mp hg).2⟩
  exact ⟨a,chosen,fun b hb => hu.chosenDigit_unique hK hi hb chosen⟩

theorem ultrafilterOn.digit_function (hu : ultrafilterOn K U) (hw : omegaSet w)
    (hK : ∀ g, belongs g K → functionGraph g w w)
    (hfinite : groundCoordinateFinite K w) :
    ∃ f, functionGraph f w w ∧ ∀ i, belongs i w → ∀ a,
      graphAt f i a ↔ groundChosenDigit U i a := by
  exact ground_definable_function w w (groundChosenDigitF 0 1 2) ![U]
    (groundChosenDigit U) (fun _ _ => realize_groundChosenDigit _ _ _ _ _)
    (fun i hi => hu.chosenDigit_exists hw hK hfinite hi)
    (fun _ hi _ ha => hu.chosenDigit_value hK hi ha)

end Michael.Internal
