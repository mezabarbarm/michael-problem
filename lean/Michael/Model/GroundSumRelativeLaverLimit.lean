module

public import Michael.Model.GroundSumRelativeLaverFinite

/-!
# Locating the first possible failure of the absolute Laver property

A first failing layer is a nonzero limit (possibly the final layer),
and all shorter layers in the model have the property. The argument
uses internal Separation, not external well-foundedness.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {T C κ K w W I H Z t : M}

theorem groundSumIteration.first_laver_failure (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hm : groundMasterSupply H Z w)
    (hn : ¬groundLaver H Z w) :
    ∃ j S L, isSubset j κ ∧ ordinalSet j ∧ isSubset w j ∧
      (∀ i, ¬isSuccessor i j) ∧ groundLayer T C w j S L ∧ ¬groundLaver S L w ∧
        ∀ i, belongs i j → ∀ P R, groundLayer T C w i P R → groundLaver P R w := by
  obtain ⟨D,hD⟩ := ground_successor κ
  let φ : Code 4 := exQ (exQ (groundLayerF 0 1 2 3 4 5 ⊓ notQ (groundLaverF 4 5 2)))
  obtain ⟨A,ha⟩ := ground_separate D φ ![T,C,w]
  have hA (j : M) : belongs j A ↔ belongs j D ∧
      ∃ S L, groundLayer T C w j S L ∧ ¬groundLaver S L w := by
    simp only [ha,φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_not,realize_groundLayer,realize_groundLaver]
    rfl
  obtain ⟨j,hj,hmin⟩ := ground_minimal (show ∃ j, belongs j A from
    ⟨κ,(hA κ).mpr ⟨(hD κ).mpr (.inr rfl),H,Z,⟨h.2.2.1,h.2.2.2.1⟩,hn⟩⟩)
  obtain ⟨hjD,S,L,hl,hbad⟩ := (hA j).mp hj
  have hκ := hs.second.cardinal.1
  have hjo := (hD.ordinal hκ).member hjD
  have hjκ : isSubset j κ := by
    rcases (hD j).mp hjD with e|rfl
    · exact hκ.1 j e
    · exact fun _ e => e
  have ih (i : M) (hi : belongs i j) (P R : M) (hp : groundLayer T C w i P R) :
      groundLaver P R w :=
    by_contra fun e => hmin i hi ((hA i).mpr ⟨(hD i).mpr (.inl (hjκ i hi)),P,R,hp,e⟩)
  refine ⟨j,S,L,hjκ,hjo,?_,?_,hl,hbad,ih⟩
  · rcases ground_ordinal_compare hs.omega.ordinal hjo with e|e|e
    · exact hjo.1 w e
    · exact e ▸ (show isSubset w w from fun _ h => h)
    · exact (hbad (h.finite_laver hs hm e hl)).elim
  · intro i hij
    have hi := (hij i).mpr (.inr rfl)
    have hiκ := hjκ i hi
    exact hbad (h.laver_layer_step hs hm hiκ hij (hs.second.limit hs.size hiκ hij) (ih i hi) hl)

end Michael.Internal
