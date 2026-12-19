module

public import Michael.Ultra.GroundWords

/-!
# Trees splitting in an internal ultrafilter

A tree contains its stem and the nodes above it. The order is inclusion.
We construct the largest tree, restriction at a node, and the common
refinement of two trees with the same stem.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω U L w s t u S T V : M}

def groundUltraSplit (Ω U T t : M) : Prop :=
  ∃ A, belongs A U ∧ ∀ e, belongs e A → ∃ u, groundUltraNext Ω t e u ∧ belongs u T

def groundUltraSplitF (Ω U T t : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let e := Fin.last (n+1)
  let u := Fin.last (n+2)
  exQ (belongsF (Fin.last n) U.castSucc ⊓
    allQ (impQ (belongsF e (Fin.last n).castSucc)
      (exQ (groundUltraNextF (l Ω) (l t) e.castSucc u ⊓ belongsF u (l T)))))

theorem realize_groundUltraSplit (Ω U T t : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraSplitF Ω U T t).Realize a v ↔ groundUltraSplit (v Ω) (v U) (v T) (v t) := by
  simp only [groundUltraSplitF,groundUltraSplit,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_groundUltraNext,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraTree (Ω w L U s T : M) : Prop :=
  belongs s T ∧ ∀ t, belongs t T → isSubset s t ∧ groundUltraWord Ω w L t ∧
    (∀ u, groundFiniteSequence u Ω w → isSubset s u → isSubset u t → belongs u T) ∧
    groundUltraSplit Ω U T t

def groundUltraTreeF (Ω w L U s T : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let t := Fin.last n
  let u := Fin.last (n+1)
  let closed := allQ (impQ (groundFiniteSequenceF u (l Ω) (l w))
    (impQ (isSubsetF (l s) u) (impQ (isSubsetF u t.castSucc) (belongsF u (l T)))))
  belongsF s T ⊓ allQ (impQ (belongsF t T.castSucc)
    (isSubsetF s.castSucc t ⊓ (groundUltraWordF Ω.castSucc w.castSucc L.castSucc t ⊓
      (closed ⊓ groundUltraSplitF Ω.castSucc U.castSucc T.castSucc t))))

theorem realize_groundUltraTree (Ω w L U s T : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraTreeF Ω w L U s T).Realize a v ↔
      groundUltraTree (v Ω) (v w) (v L) (v U) (v s) (v T) := by
  simp only [groundUltraTreeF,groundUltraTree,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundFiniteSequence,
    realize_isSubset,realize_belongs,realize_groundUltraWord,realize_groundUltraSplit,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraFull (Ω w L T : M) : Prop :=
  ∀ t, belongs t T ↔ groundUltraWord Ω w L t

def groundUltraFullF (Ω w L T : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) T.castSucc)
    (groundUltraWordF Ω.castSucc w.castSucc L.castSucc (Fin.last n)))

theorem realize_groundUltraFull (Ω w L T : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraFullF Ω w L T).Realize a v ↔ groundUltraFull (v Ω) (v w) (v L) (v T) := by
  simp only [groundUltraFullF,groundUltraFull,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,realize_belongs,realize_groundUltraWord,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundUltraTree.le_full (h : groundUltraTree Ω w L U s S)
    (ht : groundUltraFull Ω w L T) : isSubset S T :=
  fun z hz => (ht z).mpr (h.2 z hz).2.1

theorem groundUltraTree.subset_sequences (h : groundUltraTree Ω w L U s S)
    (ht : groundSequences T Ω w) : isSubset S T :=
  fun z hz => (ht z).mpr (h.2 z hz).2.1.1

variable [M ⊨ ZFC.theory]

theorem groundUltraTree.stem_unique (h : groundUltraTree Ω w L U s S)
    (h' : groundUltraTree Ω w L U t S) : s = t :=
  extensionality fun z => ⟨(h.2 t h'.1).1 z,(h'.2 s h.1).1 z⟩

theorem ground_ultra_full (Ω L : M) (hw : omegaSet w) : ∃! T, groundUltraFull Ω w L T := by
  obtain ⟨D,hd,_⟩ := ground_sequences Ω hw
  obtain ⟨T,ht⟩ := ground_separate D (groundUltraWordF 0 1 2 3) ![Ω,w,L]
  simp only [realize_groundUltraWord] at ht
  have h : groundUltraFull Ω w L T :=
    fun t => (ht t).trans ⟨And.right,fun he => ⟨(hd t).mpr he.1,he⟩⟩
  exact ⟨T,h,fun _ h' => extensionality fun t => (h' t).trans (h t).symm⟩

theorem groundUltraFull.tree (h : groundUltraFull Ω w L T) (hw : omegaSet w)
    (hl : functionGraph L Ω w) (hu : groundLong Ω w L U) (hs : isEmptySet s) :
    groundUltraTree Ω w L U s T := by
  refine ⟨(h s).mpr (.empty hw hs),fun t ht => ?_⟩
  have he := (h t).mp ht
  refine ⟨fun a ha => (hs a ha).elim,he,fun u huf _ hut => (h u).mpr (he.down huf hut),?_⟩
  obtain ⟨A,hA,ha⟩ := he.split hw hl hu
  refine ⟨A,hA,fun e he => ?_⟩
  obtain ⟨u,hu,hwu⟩ := ha e he
  exact ⟨u,hu,(h u).mpr hwu⟩

theorem groundUltraTree.prune (h : groundUltraTree Ω w L U s T) (ht : belongs t T) :
    ∃ D, groundUltraTree Ω w L U t D ∧ isSubset D T ∧
      ∀ u, belongs u D ↔ belongs u T ∧ isSubset t u := by
  obtain ⟨D,hD⟩ := ground_separate T (isSubsetF 0 1) ![t]
  simp only [realize_isSubset] at hD
  have hd (u : M) : belongs u D ↔ belongs u T ∧ isSubset t u := hD u
  refine ⟨D,⟨(hd t).mpr ⟨ht,fun _ => id⟩,?_⟩,fun u hu => ((hd u).mp hu).1,hd⟩
  intro u hu
  obtain ⟨hu,htu⟩ := (hd u).mp hu
  obtain ⟨_,hw,hcl,A,hA,ha⟩ := h.2 u hu
  refine ⟨htu,hw,?_,A,hA,?_⟩
  · intro z hz htz hzu
    exact (hd z).mpr ⟨hcl z hz (fun a he => htz a ((h.2 t ht).1 a he)) hzu,htz⟩
  · intro e he
    obtain ⟨z,hz,hzt⟩ := ha e he
    exact ⟨z,hz,(hd z).mpr ⟨hzt,fun a hx => hz.subset a (htu a hx)⟩⟩

theorem groundUltraTree.intersection (hS : groundUltraTree Ω w L U s S)
    (hT : groundUltraTree Ω w L U s T) (hu : ultrafilterOn Ω U) :
    ∃ D, groundUltraTree Ω w L U s D ∧ intersectionSet D S T := by
  obtain ⟨D,hd,_⟩ := ground_regular_inf S T
  refine ⟨D,⟨(hd s).mpr ⟨hS.1,hT.1⟩,?_⟩,hd⟩
  intro t ht
  obtain ⟨hs,ht⟩ := (hd t).mp ht
  obtain ⟨hst,hw,hcs,A,hA,ha⟩ := hS.2 t hs
  obtain ⟨_,_,hct,B,hB,hb⟩ := hT.2 t ht
  obtain ⟨E,hE,he⟩ := hu.intersection A B hA hB
  refine ⟨hst,hw,fun u huf hsu hut =>
    (hd u).mpr ⟨hcs u huf hsu hut,hct u huf hsu hut⟩,E,hE,?_⟩
  intro e hx
  obtain ⟨hea,heb⟩ := (he e).mp hx
  obtain ⟨u,hxu,hus⟩ := ha e hea
  obtain ⟨v,hxv,hvt⟩ := hb e heb
  obtain rfl := hxu.unique hxv
  exact ⟨u,hxu,(hd u).mpr ⟨hus,hvt⟩⟩

end Michael.Internal
