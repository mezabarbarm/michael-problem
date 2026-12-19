module

public import Michael.Ultra.GroundLengths

/-!
# Increasing finite words inside the ground

A word lists entries of Ω in chronological order. The length function
L on entries must increase strictly along the word. All quantifiers
over its positions use the natural numbers of the given model.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω U L w s t u e i j k m : M}

def groundUltraDigit (s L i m : M) : Prop :=
  ∃ e, graphAt s i e ∧ graphAt L e m

def groundUltraDigitF (s L i m : Fin n) : Code n :=
  exQ (graphAtF s.castSucc i.castSucc (Fin.last n) ⊓
    graphAtF L.castSucc (Fin.last n) m.castSucc)

theorem realize_groundUltraDigit (s L i m : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraDigitF s L i m).Realize a v ↔ groundUltraDigit (v s) (v L) (v i) (v m) := by
  simp only [groundUltraDigitF,groundUltraDigit,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraWord (Ω w L s : M) : Prop :=
  groundFiniteSequence s Ω w ∧ ∀ i j m n, belongs i j →
    groundUltraDigit s L i m → groundUltraDigit s L j n → belongs m n

def groundUltraWordF (Ω w L s : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc.castSucc
  let j := (Fin.last (n+1)).castSucc.castSucc
  let a := (Fin.last (n+2)).castSucc
  let b := Fin.last (n+3)
  groundFiniteSequenceF s Ω w ⊓ allQ (allQ (allQ (allQ (impQ (belongsF i j)
    (impQ (groundUltraDigitF (l s) (l L) i a)
      (impQ (groundUltraDigitF (l s) (l L) j b) (belongsF a b)))))))

theorem realize_groundUltraWord (Ω w L s : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraWordF Ω w L s).Realize a v ↔ groundUltraWord (v Ω) (v w) (v L) (v s) := by
  simp only [groundUltraWordF,groundUltraWord,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundFiniteSequence,
    realize_groundUltraDigit,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraNext (Ω s e t : M) : Prop :=
  ∃ i j, functionGraph s i Ω ∧ isSuccessor i j ∧ functionGraph t j Ω ∧
    isSubset s t ∧ graphAt t i e

def groundUltraNextF (Ω s e t : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  exQ (exQ (functionGraphF (l s) i (l Ω) ⊓ (isSuccessorF i j ⊓
    (functionGraphF (l t) j (l Ω) ⊓ (isSubsetF (l s) (l t) ⊓ graphAtF (l t) i (l e))))))

theorem realize_groundUltraNext (Ω s e t : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraNextF Ω s e t).Realize a v ↔ groundUltraNext (v Ω) (v s) (v e) (v t) := by
  simp only [groundUltraNextF,groundUltraNext,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_functionGraph,realize_isSuccessor,
    realize_isSubset,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

theorem groundUltraDigit.mono (h : groundUltraDigit s L i m) (hst : isSubset s t) :
    groundUltraDigit t L i m := by
  obtain ⟨e,he,hm⟩ := h
  exact ⟨e,he.mono hst,hm⟩

theorem groundUltraWord.down (h : groundUltraWord Ω w L t) (hs : groundFiniteSequence s Ω w)
    (hst : isSubset s t) : groundUltraWord Ω w L s :=
  ⟨hs,fun i j m n hij ha hb => h.2 i j m n hij (ha.mono hst) (hb.mono hst)⟩

theorem groundUltraNext.subset (h : groundUltraNext Ω s e t) : isSubset s t := by
  obtain ⟨_,_,_,_,_,hst,_⟩ := h
  exact hst

variable [M ⊨ ZFC.theory]

theorem groundUltraNext.unique (h : groundUltraNext Ω s e t)
    (h' : groundUltraNext Ω s e u) : t = u := by
  obtain ⟨i,j,hs,hj,ht,hst,he⟩ := h
  obtain ⟨i',j',hs',hj',hu,hsu,he'⟩ := h'
  obtain rfl := hs.domain_unique hs'
  obtain rfl := hj.unique hj'
  apply (show functionOn t j from ⟨Ω,ht⟩).ext ⟨Ω,hu⟩
  intro k hk a
  have h : ∃ x, graphAt t k x ∧ graphAt u k x := by
    rcases (hj k).mp hk with hki|rfl
    · obtain ⟨x,_,hx,_⟩ := hs.2 _ hki
      exact ⟨x,hx.mono hst,hx.mono hsu⟩
    · exact ⟨e,he,he'⟩
  obtain ⟨x,hx,hx'⟩ := h
  exact ⟨fun ha => ht.single hk hx ha ▸ hx',fun ha => hu.single hk hx' ha ▸ hx⟩

omit [M ⊨ ZFC.theory] in
theorem groundUltraWord.empty (hw : omegaSet w) (hs : isEmptySet s) :
    groundUltraWord Ω w L s := by
  obtain ⟨i,hi,he⟩ := hw.1.1
  refine ⟨⟨i,hi,fun p hp => (hs p hp).elim,fun x hx => (he x hx).elim⟩,?_⟩
  rintro _ _ _ _ _ ⟨_,⟨p,hp,_⟩,_⟩
  exact (hs p hp).elim

private theorem digit_bound (hw : omegaSet w) (hl : functionGraph L Ω w)
    (hi : belongs i w) (hs : functionGraph s i Ω) :
    ∃ k, belongs k w ∧ ∀ j m, belongs j i → groundUltraDigit s L j m → belongs m k := by
  obtain ⟨f,hf,he⟩ := ground_definable_function i w
    (groundUltraDigitF 0 1 2 3) ![s,L] (groundUltraDigit s L)
    (fun _ _ => realize_groundUltraDigit _ _ _ _ _ _) (by
      intro j hj
      obtain ⟨e,he,hje,hu⟩ := hs.2 j hj
      obtain ⟨m,_,hem,hm⟩ := hl.2 e he
      refine ⟨m,⟨e,hje,hem⟩,?_⟩
      rintro n ⟨d,hd,hn⟩
      exact hm n (hu d hd ▸ hn)) (by
      rintro j hj _ ⟨e,hje,hem⟩
      exact hl.value (hs.value hj hje) hem)
  obtain ⟨k,hk,h⟩ := hw.finite_values_bounded hi hf
  exact ⟨k,hk,fun j m hj hd => h j m hj ((he j hj m).mpr hd)⟩

/-- Above every word, a set of immediate extensions belongs to U. -/
theorem groundUltraWord.split (h : groundUltraWord Ω w L s) (hw : omegaSet w)
    (hl : functionGraph L Ω w) (hu : groundLong Ω w L U) :
    ∃ A, belongs A U ∧ ∀ e, belongs e A →
      ∃ t, groundUltraNext Ω s e t ∧ groundUltraWord Ω w L t := by
  obtain ⟨i,hi,hs⟩ := h.1
  obtain ⟨k,hk,hbd⟩ := digit_bound hw hl hi hs
  obtain ⟨A,ha,htail⟩ := hu k hk
  refine ⟨A,ha,fun e he => ?_⟩
  obtain ⟨he,m,hem,hkm⟩ := (htail e).mp he
  obtain ⟨j,t,hj,hij,ht,hst,hte⟩ := groundFiniteSequence.append hw hi hs he
  refine ⟨t,⟨i,j,hs,hij,ht,hst,hte⟩,⟨j,hj,ht⟩,?_⟩
  intro a b r n hab har hbn
  have hold (x y : M) (hx : belongs x i) (hxy : groundUltraDigit t L x y) :
      groundUltraDigit s L x y := by
    obtain ⟨c,hc,hcy⟩ := hxy
    obtain ⟨d,_,hd,_⟩ := hs.2 _ hx
    exact ⟨c,ht.single ((hij x).mpr (.inl hx)) (hd.mono hst) hc ▸ hd,hcy⟩
  obtain ⟨d,hd,hdn⟩ := hbn
  have hbj := (show functionOn t j from ⟨Ω,ht⟩).domain hd
  rcases (hij b).mp hbj with hbi|rfl
  · exact h.2 a b r n hab (hold _ _ ((hw.member_ordinal hi).1 b hbi a hab) har)
      (hold _ _ hbi ⟨d,hd,hdn⟩)
  · obtain rfl := ht.single hbj hte hd
    obtain rfl := hl.single he hem hdn
    exact (hw.member_ordinal (hl.value he hem)).1 k hkm r (hbd a r hab (hold _ _ hab har))

end Michael.Internal
