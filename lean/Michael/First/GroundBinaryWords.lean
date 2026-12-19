module

public import Michael.First.GroundLabelOrder
public import Michael.Forcing.GroundFiniteUnions

/-!
# Finite levels of the binary tree of addresses

All finiteness and all bounds are internal, even at a nonstandard level.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundShortWords (T A k : M) : Prop :=
  ∀ s, belongs s T ↔ belongs s A ∧ ∃ i, functionOn s i ∧ isSubset i k

def groundShortWordsF (T A k : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) T.castSucc) ((belongsF (Fin.last n) A.castSucc ⊓ exQ
    (functionOnF (Fin.last n).castSucc (Fin.last (n+1)) ⊓ isSubsetF (Fin.last (n+1))
    k.castSucc.castSucc))))

theorem realize_groundShortWords (T A k : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundShortWordsF T A k).Realize env vec ↔ groundShortWords (vec T) (vec A) (vec k) := by
  simp only [groundShortWordsF, groundShortWords, allQ, iffQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_belongs, realize_functionOn, realize_isSubset, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelBound (d k m : M) : Prop :=
  ∀ s i j, graphAt d s j → functionOn s i → isSubset i k → belongs j m

def groundLabelBoundF (d k m : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (allQ (allQ (impQ (graphAtF (l3 d) (Fin.last n).castSucc.castSucc (Fin.last (n+2))) (impQ
    (functionOnF (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc) (impQ (isSubsetF
    (Fin.last (n+1)).castSucc (l3 k)) (belongsF (Fin.last (n+2)) (l3 m)))))))

theorem realize_groundLabelBound (d k m : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelBoundF d k m).Realize env vec ↔ groundLabelBound (vec d) (vec k) (vec m) := by
  simp only [groundLabelBoundF, groundLabelBound, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_graphAt, realize_functionOn, realize_isSubset,
    realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w A d X B e o S T V i j k m : M}

theorem groundFinite.product_doubleton (hw : omegaSet w) (hs : groundFinite S w)
    (hb : doubleton B e o) (hv : groundProduct V S B) : groundFinite V w := by
  have part (a : M) : ∃ D, groundFinite D w ∧
      ∀ x, belongs x S → ∀ p, pairCode p x a → belongs p D := by
    obtain ⟨D,f,hf,he⟩ := ground_function S (pairCodeF 2 1 0) ![a] (by
      intro x _
      simp only [realize_pairCode]
      obtain ⟨p,hp⟩ := pairCode_exists x a
      exact ⟨p,hp,fun _ h => h.unique hp⟩)
    simp only [realize_pairCode] at he
    exact ⟨D,hs.image hf,fun x hx p hp => hf.1.value hx ((he x hx p).mpr hp)⟩
  obtain ⟨D,hD,hD'⟩ := part e
  obtain ⟨E,hE,hE'⟩ := part o
  apply groundFinite.union hw hD hE
  intro p hp
  obtain ⟨x,hx,a,ha,hp⟩ := (hv p).mp hp
  rcases (hb a).mp ha with rfl | rfl
  · exact .inl (hD' x hx p hp)
  · exact .inr (hE' x hx p hp)

theorem groundFunctions.binary_finite (hw : omegaSet w) (hb : doubleton B e o)
    (hi : belongs i w) (hX : groundFunctions X i B) : groundFinite X w := by
  let φ : Code 3 := allQ (impQ (groundFunctionsF 3 2 0) (groundFiniteF 3 1))
  have h := ground_omega_induction hw φ ![B,w]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_groundFunctions,realize_groundFinite] at h
  apply h _ _ i hi X hX
  · intro j hj Y hY
    apply groundFinite.singleton (x := j) hw
    intro f
    constructor
    · intro hf
      apply isEmptySet.unique _ hj
      intro p hp
      obtain ⟨x,hx,_,_,_⟩ := ((hY f).mp hf).1 p hp
      exact hj x hx
    · intro he
      subst f
      exact (hY j).mpr ⟨fun p hp => (hj p hp).elim,fun x hx => (hj x hx).elim⟩
  · intro i _ ih j hs Y hY
    obtain ⟨S,hS,_⟩ := ground_functions i B
    obtain ⟨V,hV,_⟩ := ground_product S B
    obtain ⟨m,hm,he⟩ := (ih S hS).product_doubleton hw hb hV
    exact ⟨m,hm,(groundFunctions.successor_embeds hs hY hS hV).trans he⟩

theorem ground_short_words (A k : M) : ∃! T, groundShortWords T A k := by
  obtain ⟨T,hT⟩ := ground_separate A (exQ (functionOnF 1 2 ⊓ isSubsetF 2 0)) ![k]
  have ht : groundShortWords T A k := by
    intro s
    simp only [hT,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_functionOn,realize_isSubset]
    rfl
  exact ⟨T,ht,fun U hU => extensionality fun s => (hU s).trans (ht s).symm⟩

theorem groundShortWords.finite (h : groundLabelSpace w A d X)
    (hk : belongs k w) (ht : groundShortWords T A k) : groundFinite T w := by
  obtain ⟨a,b,B,_,_,hb,hA⟩ := h.2.1
  let φ : Code 3 := allQ (impQ (groundShortWordsF 3 0 2) (groundFiniteF 3 1))
  have hi := ground_omega_induction h.1 φ ![A,w]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_groundShortWords,realize_groundFinite] at hi
  have level (k : M) (hk : belongs k w) :
      ∃ Y, groundFinite Y w ∧ ∀ s, belongs s A → functionOn s k → belongs s Y := by
    obtain ⟨Y,hY,_⟩ := ground_functions k B
    refine ⟨Y,hY.binary_finite h.1 hb hk,?_⟩
    rintro s hs ⟨_,hf⟩
    obtain ⟨l,_,hs⟩ := (hA s).mp hs
    obtain rfl := hf.domain_unique hs
    exact (hY _).mpr hs
  apply hi _ _ k hk T ht
  · intro i he U hU
    obtain ⟨j,hj,hj'⟩ := h.1.1.1
    obtain rfl := he.unique hj'
    obtain ⟨Y,hY,hy⟩ := level i hj
    apply hY.of_subset
    intro s hs
    obtain ⟨ha,m,hf,hm⟩ := (hU s).mp hs
    obtain rfl := (show isEmptySet m from fun z hz => he z (hm z hz)).unique he
    exact hy _ ha hf
  · intro i hi ih j hs U hU
    obtain ⟨l,hl,hl'⟩ := h.1.1.2 i hi
    have hj : belongs j w := (extensionality fun x => (hl' x).trans (hs x).symm) ▸ hl
    obtain ⟨Y,hY,hy⟩ := level j hj
    obtain ⟨V,hV,_⟩ := ground_short_words A i
    apply groundFinite.union h.1 (ih V hV) hY
    intro s hsu
    obtain ⟨ha,m,hf,hm⟩ := (hU s).mp hsu
    obtain ⟨l,hl,hlf⟩ := (hA s).mp ha
    obtain ⟨_,hf'⟩ := hf
    obtain rfl := hf'.domain_unique hlf
    by_cases him : belongs i m
    · have he : j = m := extensionality fun x => ⟨fun hx => by
        rcases (hs x).mp hx with hx | rfl
        · exact (h.1.member_ordinal hl).1 i him x hx
        · exact him, hm x⟩
      exact .inr (hy _ ha (he.symm ▸ (show functionOn s m from ⟨B,hlf⟩)))
    · refine .inl ((hV _).mpr ⟨ha,m,⟨B,hlf⟩,fun x hx => ?_⟩)
      exact ((hs x).mp (hm x hx)).resolve_right (fun he => him (he ▸ hx))

/-- One initial block of a labelling controls every address through level k. -/
theorem groundLabelSpace.bound (h : groundLabelSpace w A d X) (hk : belongs k w) :
    ∃ m, belongs m w ∧ groundLabelBound d k m := by
  obtain ⟨T,hT,_⟩ := ground_short_words A k
  obtain ⟨m,hm,hb⟩ := (hT.finite h hk).values_bounded_on h.1 h.index.1
    (fun s hs => ((hT s).mp hs).1)
  exact ⟨m,hm,fun s i j hj hf hi => hb s j
    ((hT s).mpr ⟨h.indexDomain.domain hj,i,hf,hi⟩) hj⟩

end Michael.Internal
