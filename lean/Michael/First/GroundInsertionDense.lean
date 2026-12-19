module

public import Michael.First.GroundInsertionUniform

/-!
# Dense insertion and finite fronts along a generic filter

The family Z is an internal set meeting every delay. For a generic
filter the target and cutoff are fixed once, before the level is chosen.
At each level a single binary word works for every labelling in a
condition of the filter, and all the relevant digits can be decided there.
No external filter is asserted to be an element of the ground model.
-/

@[expose] public section

set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]

def groundInsertionFamily (w a Z : M) : Prop :=
  ∀ q, groundMonPlus w q → ∃ z, belongs z Z ∧ functionGraph z w w ∧
    groundUltraMono z ∧ groundGap w z a q

def groundInsertionWitness (w A d a Z Q : M) : Prop :=
  ∃ z N, belongs z Z ∧ functionGraph z w w ∧ groundUltraMono z ∧ belongs N w ∧
    ∀ y, belongs y Q → groundLabelInsert w A d a z N y

variable [M ⊨ ZFC.theory] {w X A d D R a Z m : M} {G : Set M}

theorem groundLabelOrder.insertion_dense (H : groundLabelOrder w A d X D R)
    (ha : functionGraph a w w) (hZ : groundInsertionFamily w a Z) :
    ∃ B, groundDense D R B ∧ ∀ Q, belongs Q B → groundInsertionWitness w A d a Z Q := by
  let φ : Code 6 := exQ (exQ (belongsF 6 4 ⊓ (functionGraphF 6 0 0 ⊓
    (groundUltraMonoF 6 ⊓ (belongsF 7 0 ⊓ allQ (impQ (belongsF 8 5)
      (groundLabelInsertF 0 1 2 3 6 7 8)))))))
  obtain ⟨B,hB⟩ := ground_separate D φ ![w,A,d,a,Z]
  have eqv (Q : M) : belongs Q B ↔ belongs Q D ∧ groundInsertionWitness w A d a Z Q := by
    simp only [hB, φ, groundInsertionWitness, exQ, allQ, impQ, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_belongs, realize_functionGraph, realize_groundUltraMono, realize_groundLabelInsert]
    rfl
  refine ⟨B,⟨fun _ h => ((eqv _).mp h).1,?_⟩,fun _ h => ((eqv _).mp h).2⟩
  intro P hp
  obtain ⟨q,N,hq,hN,hins⟩ := H.insertion hp ha
  obtain ⟨z,hz,hf,hm,hgap⟩ := hZ q hq
  obtain ⟨Q,hQ,he⟩ := hins z hf hm hgap
  exact ⟨Q,(eqv _).mpr ⟨((H.2.2.at_iff Q P).mp hQ).1,z,N,hz,hf,hm,hN,he⟩,hQ⟩

theorem GroundGeneric.insertion (hG : GroundGeneric D R G) (H : groundLabelOrder w A d X D R)
    (ha : functionGraph a w w) (hZ : groundInsertionFamily w a Z) :
    ∃ Q ∈ G, groundInsertionWitness w A d a Z Q := by
  obtain ⟨B,hB,h⟩ := H.insertion_dense ha hZ
  obtain ⟨Q,hQ,hQB⟩ := hG.meet B hB
  exact ⟨Q,hQ,h Q hQB⟩

theorem GroundGeneric.label_prefix (hG : GroundGeneric D R G) (H : groundLabelOrder w A d X D R)
    (hm : belongs m w) :
    ∃ Q ∈ G, ∃ s, functionGraph s m w ∧ ∀ y, belongs y Q → isSubset s y := by
  let φ : Code 3 := exQ (functionGraphF 3 0 1 ⊓ allQ (impQ (belongsF 4 2) (isSubsetF 3 4)))
  obtain ⟨B,hB⟩ := ground_separate D φ ![m,w]
  have eqv (Q : M) : belongs Q B ↔ belongs Q D ∧
      ∃ s, functionGraph s m w ∧ ∀ y, belongs y Q → isSubset s y := by
    simp only [hB, φ, exQ, allQ, impQ, BoundedFormula.realize_ex,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      realize_belongs, realize_functionGraph, realize_isSubset]
    rfl
  have hd : groundDense D R B := by
    refine ⟨fun _ h => ((eqv _).mp h).1,?_⟩
    intro P hp
    obtain ⟨Q,s,hQ,hs,h⟩ := H.decide hp hm
    exact ⟨Q,(eqv _).mpr ⟨((H.2.2.at_iff Q P).mp hQ).1,s,hs,h⟩,hQ⟩
  obtain ⟨Q,hQ,hQB⟩ := hG.meet B hd
  exact ⟨Q,hQ,((eqv _).mp hQB).2⟩

/-- The same z and N work at every level, with one finite front decided
uniformly over a condition in G below the initial witness. -/
theorem GroundGeneric.insertion_fronts (hG : GroundGeneric D R G)
    (H : groundLabelOrder w A d X D R)
    (ha : functionGraph a w w) (hZ : groundInsertionFamily w a Z) :
    ∃ z N, belongs z Z ∧ functionGraph z w w ∧ groundUltraMono z ∧ belongs N w ∧
      ∃ P ∈ G, ∀ k, belongs k w → ∃ Q ∈ G, graphAt R Q P ∧
        ∃ u m s, belongs u A ∧ functionOn u k ∧ belongs m w ∧
          groundLabelBound d k m ∧ functionGraph s m w ∧
          ∀ y, belongs y Q → isSubset s y ∧ groundLabelFront d a z N u y := by
  obtain ⟨P,hP,z,N,hz,hf,hmono,hN,hin⟩ := hG.insertion H ha hZ
  refine ⟨z,N,hz,hf,hmono,hN,P,hP,fun k hk => ?_⟩
  obtain ⟨m,hm,hbound⟩ := H.1.bound hk
  obtain ⟨T,hT,s,hs,hfix⟩ := hG.label_prefix H hm
  obtain ⟨Q,hQ,hqp,hqt⟩ := hG.directed hP hT
  have hsub := ((H.2.2.at_iff Q P).mp hqp).2.2
  have hsub' := ((H.2.2.at_iff Q T).mp hqt).2.2
  have hc := (H.2.1 Q).mp (hG.domain hQ)
  obtain ⟨x,hx⟩ := hc.2.1
  obtain ⟨u,hu,hku,hfront⟩ := hin x (hsub _ hx) k hk
  refine ⟨Q,hQ,hqp,u,m,s,hu,hku,hm,hbound,hs,fun y hy => ?_⟩
  have hsy := hfix _ (hsub' _ hy)
  exact ⟨hsy,hfront.transfer H.1 hbound hku hk (hc.1.1 _ hy) ⟨w,hs⟩
    (hfix _ (hsub' _ hx)) hsy⟩

end Michael.Internal

