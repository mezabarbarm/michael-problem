module

public import Michael.Forcing.GroundOrdinalRecursion

/-!
# The fixed coordinate alphabets inside the ground model

For an ordinal κ and an index set K of the ground, form the sequence
of alphabets of Iteration/Alphabet.lean. At each i the raw prefixes
are all internal dependent functions into the earlier alphabets. A
letter is either the empty set or the singleton of a function from K
into the power set of those prefixes. No countability restriction on
the raw prefixes is imposed at this point.

The recursion uses the ordinal and power sets of the given structure.
The later comparison tables and the choice of κ and K are separate.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}

/-- The graph f is an internal dependent function over i, with coordinate
sets specified by the graph g. -/
def groundPrefix (f i g : M) : Prop :=
  functionOn f i ∧ ∀ j x, graphAt f j x → ∃ Y, graphAt g j Y ∧ belongs x Y

def groundPrefixF (f i g : Fin n) : Code n :=
  functionOnF f i ⊓ allQ (allQ (impQ
    (graphAtF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (exQ (graphAtF g.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
      (Fin.last (n+2)) ⊓ belongsF (Fin.last (n+1)).castSucc (Fin.last (n+2))))))

theorem realize_groundPrefix (f i g : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundPrefixF f i g).Realize a v ↔ groundPrefix (v f) (v i) (v g) := by
  simp only [groundPrefixF, groundPrefix, allQ, exQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_functionOn, realize_graphAt, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

def groundPrefixes (X i g : M) : Prop := ∀ f, belongs f X ↔ groundPrefix f i g

def groundPrefixesF (X i g : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) X.castSucc)
    (groundPrefixF (Fin.last n) i.castSucc g.castSucc))

theorem realize_groundPrefixes (X i g : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundPrefixesF X i g).Realize a v ↔ groundPrefixes (v X) (v i) (v g) := by
  simp only [groundPrefixesF, groundPrefixes, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_groundPrefix, realize_belongs,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- The empty set represents the blank. A nonblank letter is the singleton
of the graph that it encodes, including when the graph is empty. -/
def groundLetter (w K E : M) : Prop :=
  isEmptySet w ∨ ∃ f, singletonSet w f ∧ functionGraph f K E

def groundLetterF (w K E : Fin n) : Code n :=
  isEmptySetF w ⊔ exQ (singletonSetF w.castSucc (Fin.last n) ⊓
    functionGraphF (Fin.last n) K.castSucc E.castSucc)

theorem realize_groundLetter (w K E : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLetterF w K E).Realize a v ↔ groundLetter (v w) (v K) (v E) := by
  simp only [groundLetterF, groundLetter, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, realize_isEmptySet,
    realize_singletonSet, realize_functionGraph, Fin.snoc_last, Fin.snoc_castSucc]

def groundLetters (Y K E : M) : Prop := ∀ w, belongs w Y ↔ groundLetter w K E

def groundLettersF (Y K E : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) Y.castSucc)
    (groundLetterF (Fin.last n) K.castSucc E.castSucc))

theorem realize_groundLetters (Y K E : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLettersF Y K E).Realize a v ↔ groundLetters (v Y) (v K) (v E) := by
  simp only [groundLettersF, groundLetters, allQ, iffQ, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_groundLetter, realize_belongs,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- The next alphabet uses the power set of the full internal prefix set. -/
def groundAlphabetStep (K i g Y : M) : Prop :=
  ∃ X E, groundPrefixes X i g ∧ powerSet E X ∧ groundLetters Y K E

def groundAlphabetStepF (K i g Y : Fin n) : Code n :=
  exQ (exQ (groundPrefixesF (Fin.last n).castSucc i.castSucc.castSucc g.castSucc.castSucc ⊓
    (powerSetF (Fin.last (n+1)) (Fin.last n).castSucc ⊓
     groundLettersF Y.castSucc.castSucc K.castSucc.castSucc (Fin.last (n+1)))))

theorem realize_groundAlphabetStep (K i g Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundAlphabetStepF K i g Y).Realize a v ↔
      groundAlphabetStep (v K) (v i) (v g) (v Y) := by
  simp only [groundAlphabetStepF, groundAlphabetStep, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundPrefixes, realize_powerSet, realize_groundLetters,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- The graph of the full family of raw alphabets indexed by κ. -/
def groundAlphabet (κ K C : M) : Prop :=
  functionOn C κ ∧ ∀ i Y, graphAt C i Y →
    ∃ g, functionOn g i ∧ isSubset g C ∧ groundAlphabetStep K i g Y

variable [M ⊨ ZFC.theory] {κ K C i g Y X E : M}

theorem ground_prefixes (hg : functionOn g i) : ∃! X, groundPrefixes X i g := by
  obtain ⟨B,hg⟩ := hg
  obtain ⟨U,hU⟩ := ground_union B
  obtain ⟨D,hD⟩ := ground_pair_bound i U
  obtain ⟨Q,hQ⟩ := ground_powerset D
  obtain ⟨X,hX⟩ := ground_separate Q (groundPrefixF 2 0 1) ![i,g]
  have hx (f : M) : belongs f X ↔ belongs f Q ∧ groundPrefix f i g := by
    simp only [hX,realize_groundPrefix]
    rfl
  have he : groundPrefixes X i g := by
    intro f
    refine (hx f).trans ⟨And.right,fun hf => ⟨(hQ f).mpr ?_,hf⟩⟩
    intro p hp
    obtain ⟨_,hdom⟩ := hf.1
    obtain ⟨j,hj,x,_,hpair⟩ := hdom.1 p hp
    obtain ⟨A,hA,hxA⟩ := hf.2 j x ⟨p,hp,hpair⟩
    obtain ⟨Z,hZ,_,huniq⟩ := hg.2 j hj
    have hab : belongs A B := (huniq A hA).symm ▸ hZ
    exact hD j hj x ((hU x).mpr ⟨A,hab,hxA⟩) p hpair
  exact ⟨X,he,fun W hw => extensionality fun f => (hw f).trans (he f).symm⟩

theorem ground_letters (K E : M) : ∃! Y, groundLetters Y K E := by
  obtain ⟨D,hD⟩ := ground_pair_bound K E
  obtain ⟨F,hF⟩ := ground_powerset D
  obtain ⟨Q,hQ⟩ := ground_powerset F
  obtain ⟨Y,hY⟩ := ground_separate Q (groundLetterF 2 0 1) ![K,E]
  have hy (w : M) : belongs w Y ↔ belongs w Q ∧ groundLetter w K E := by
    simp only [hY,realize_groundLetter]
    rfl
  have he : groundLetters Y K E := by
    intro w
    refine (hy w).trans ⟨And.right,fun hw => ⟨(hQ w).mpr ?_,hw⟩⟩
    intro f hf
    rcases hw with he | ⟨g,hg,hfun⟩
    · exact (he f hf).elim
    obtain rfl := (hg f).mp hf
    apply (hF f).mpr
    intro p hp
    obtain ⟨k,hk,z,hz,hpair⟩ := hfun.1 p hp
    exact hD _ hk _ hz _ hpair
  exact ⟨Y,he,fun W hw => extensionality fun f => (hw f).trans (he f).symm⟩

theorem ground_alphabet_step (K : M) (hg : functionOn g i) :
    ∃! Y, groundAlphabetStep K i g Y := by
  obtain ⟨X,hX,hxu⟩ := ground_prefixes hg
  obtain ⟨E,hE⟩ := ground_powerset X
  obtain ⟨Y,hY,hyu⟩ := ground_letters K E
  refine ⟨Y,⟨X,E,hX,hE,hY⟩,?_⟩
  rintro W ⟨X',E',hX',hE',hW⟩
  have he := hxu X' hX'
  subst X'
  have he : E' = E := extensionality fun z => (hE' z).trans (hE z).symm
  subst E'
  exact hyu W hW

/-- Construct the alphabet sequence on any ordinal of the given model.
No family of all external functions enters the construction. -/
theorem ground_alphabet (κ K : M) (hκ : ordinalSet κ) : ∃! C, groundAlphabet κ K C := by
  let φ : Code 4 := groundAlphabetStepF 0 1 2 3
  have hφ (i g Y : M) : groundStep φ ![K] i g Y ↔ groundAlphabetStep K i g Y := by
    unfold groundStep φ
    rw [realize_groundAlphabetStep]
    rfl
  have h := ground_ordinal_recursion κ hκ φ ![K] (fun i _ g hg => by
    simp only [hφ]
    exact ground_alphabet_step K hg)
  simp only [groundAlphabet,recursiveEntries,hφ] at h ⊢
  exact h

/-- Reading a coordinate against the full sequence gives the same raw
prefix product as reading it against the restricted sequence. -/
theorem groundAlphabet.coordinate (h : groundAlphabet κ K C) (hκ : ordinalSet κ)
    (hi : belongs i κ) : ∃ Y, graphAt C i Y ∧ groundAlphabetStep K i C Y := by
  obtain ⟨_,hC⟩ := h.1
  obtain ⟨Y,_,hY,_⟩ := hC.2 i hi
  obtain ⟨g,hg,hgC,X,E,hX,hE,hletters⟩ := h.2 i Y hY
  refine ⟨Y,hY,X,E,?_,hE,hletters⟩
  intro f
  apply (hX f).trans
  unfold groundPrefix
  refine and_congr_right fun hf => ?_
  constructor
  · intro h' j x hx
    obtain ⟨Z,⟨p,hp,hpair⟩,hz⟩ := h' j x hx
    exact ⟨Z,⟨p,hgC p hp,hpair⟩,hz⟩
  · intro h' j x hx
    obtain ⟨Z,hZ,hz⟩ := h' j x hx
    have hj := hf.domain hx
    obtain ⟨_,hg⟩ := hg
    obtain ⟨W,_,⟨p,hp,hpair⟩,_⟩ := hg.2 _ hj
    obtain ⟨_,_,_,hun⟩ := hC.2 j (hκ.1 _ hi _ hj)
    have he : W = Z := (hun W ⟨p,hgC p hp,hpair⟩).trans (hun Z hZ).symm
    exact ⟨W,⟨p,hp,hpair⟩,he.symm ▸ hz⟩

omit [M ⊨ ZFC.theory] in
/-- The same blank code is available at each coordinate. -/
theorem groundAlphabet.blank (h : groundAlphabet κ K C) {e : M} (he : isEmptySet e)
    (hY : graphAt C i Y) : belongs e Y := by
  obtain ⟨_,_,_,_,_,_,_,hletters⟩ := h.2 i Y hY
  exact (hletters e).mpr (.inl he)

end Michael.Internal
