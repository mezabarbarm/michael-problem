module

public import Michael.Ultra.GroundSlowLayout

/-! # A single image point dominating an old real

Eventual success of the ultrafilter requests yields one internal word
of choices and one common threshold for all coordinates. We need no
countable enumeration of the old reals.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w B E L U C F g N : M}

theorem groundLabelAlphabet.choice_above (h : groundLabelAlphabet w B E)
    (hs : ∀ i A, graphAt E i A → ¬belongs i N → ∃ t, belongs t A ∧ groundUltraAbove t g) :
    ∃ F, groundLabelWord w B E F ∧ ∀ i t, graphAt F i t → ¬belongs i N → groundUltraAbove t g := by
  let φ : Code 5 := (exQ (graphAtF 0 3 5 ⊓ belongsF 4 5)) ⊓
    (impQ (notQ (belongsF 3 1)) (groundUltraAboveF 4 2))
  have he (i t : M) : φ.Realize default (Fin.snoc (Fin.snoc ![E,N,g] i) t) ↔
      (∃ A, graphAt E i A ∧ belongs t A) ∧ (¬belongs i N → groundUltraAbove t g) := by
    simp only [φ,exQ,impQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,BoundedFormula.realize_inf,realize_graphAt,realize_belongs,
      realize_groundUltraAbove]
    rfl
  obtain ⟨F,hF,hchoose⟩ := ground_uniformize w φ ![E,N,g] (by
    intro i hi
    obtain ⟨A,hA,_⟩ := h.1.entry hi
    by_cases hN : belongs i N
    · obtain ⟨t,ht⟩ := (h.2 i A hA).2.2
      exact ⟨t,(he i t).mpr ⟨⟨A,hA,ht⟩,fun e => (e hN).elim⟩⟩
    · obtain ⟨t,ht,htg⟩ := hs i A hA hN
      exact ⟨t,(he i t).mpr ⟨⟨A,hA,ht⟩,fun _ => htg⟩⟩)
  simp only [he] at hchoose
  refine ⟨F,⟨hF.bounded_by ?_,?_⟩,fun i t hit => (hchoose i t hit).2⟩
  · intro i t hit
    obtain ⟨A,hiA,ht⟩ := (hchoose i t hit).1
    exact (h.2 i A hiA).1 t ht
  · intro i t A hit hiA
    obtain ⟨A',hiA',ht⟩ := (hchoose i t hit).1
    exact (h.1.single hiA' hiA) ▸ ht

theorem groundSlowLayout.domination (h : groundSlowLayout w B E L U C)
    (hw : omegaSet w) (hN : belongs N w)
    (hs : ∀ i A, graphAt E i A → ¬belongs i N → ∃ t, belongs t A ∧ groundUltraAbove t g) :
    ∃ y, groundSlowImage w B E L U C y ∧ groundEventuallyLE g y w := by
  obtain ⟨F,hF,hdom⟩ := h.alphabet.choice_above hs
  obtain ⟨v,y,hv,hy,hp,hb⟩ := h.output hw hF
  obtain ⟨K,_,_,_,hNK,_,_,_,hK,_,_⟩ := h.row N hN
  refine ⟨y,⟨F,v,hF,hv,hy,hp,hb⟩,K,hK,?_⟩
  intro k hk hkK a b hgk hyk
  obtain ⟨i,l,m,hil,him,hlk,hkm⟩ := h.cover hw hk
  have hi := h.left.domain hil
  obtain ⟨r,hir,_⟩ := h.prev.entry hi
  obtain ⟨t,_,hit,_⟩ := hF.1.2 i hi
  have hiN : ¬belongs i N := fun e => hkK (h.ordered i N m K e him hNK k hkm)
  exact (hb i l m r t hil him hir hit).dominates hp (hdom i t hit hiN) hv hk hlk hkm hgk hyk

end Michael.Internal
