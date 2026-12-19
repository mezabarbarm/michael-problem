module

public import Michael.First.GroundLabelBudget
public import Michael.First.GroundLabelMaster

/-!
# Local constraints for reading the possible values of a name

A terminal family controls all digits of one reading above each of
its members. Approximating those readings far enough controls every
coordinate for which the chosen child leaves the finite tree.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundSlalomCovers (I y : M) : Prop :=
  ∀ i a V, graphAt y i a → graphAt I i V → belongs a V

def groundSlalomCoversF (I y : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (allQ (allQ (impQ (graphAtF (l3 y) (Fin.last n).castSucc.castSucc (Fin.last
    (n+1)).castSucc) (impQ (graphAtF (l3 I) (Fin.last n).castSucc.castSucc (Fin.last (n+2)))
    (belongsF (Fin.last (n+1)).castSucc (Fin.last (n+2)))))))

theorem realize_groundSlalomCovers (I y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundSlalomCoversF I y).Realize env vec ↔ groundSlalomCovers (vec I) (vec y) := by
  simp only [groundSlalomCoversF, groundSlalomCovers, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_graphAt, realize_belongs, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelReadCenter (w A d X R B W g P v C I : M) : Prop :=
  groundLabelCenter w A d X v P C ∧ groundSlalom w g I ∧ ∀ x, belongs x C → ∃ y,
    groundLabelReading R P w B W x y ∧ groundSlalomCovers I y

def groundLabelReadCenterF (w A d X R B W g P v C I : Fin n) : Code n :=
  groundLabelCenterF w A d X v P C ⊓ (groundSlalomF w g I ⊓ allQ (impQ (belongsF (Fin.last n)
    C.castSucc) (exQ (groundLabelReadingF R.castSucc.castSucc P.castSucc.castSucc
    w.castSucc.castSucc B.castSucc.castSucc W.castSucc.castSucc (Fin.last n).castSucc (Fin.last
    (n+1)) ⊓ groundSlalomCoversF I.castSucc.castSucc (Fin.last (n+1))))))

theorem realize_groundLabelReadCenter (w A d X R B W g P v C I : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelReadCenterF w A d X R B W g P v C I).Realize env vec ↔ groundLabelReadCenter (vec
      w) (vec A) (vec d) (vec X) (vec R) (vec B) (vec W) (vec g) (vec P) (vec v) (vec C) (vec I)
      := by
  simp only [groundLabelReadCenterF, groundLabelReadCenter, allQ, impQ, exQ,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, realize_groundLabelCenter, realize_groundSlalom, realize_belongs,
    realize_groundLabelReading, realize_groundSlalomCovers, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelReadPair (w A d X R B W g x b : M) : Prop :=
  ∃ P v i C I, groundLabelTag x P v i ∧ pairCode b C I ∧ groundLabelReadCenter w A d X R B W g P v
    C I

def groundLabelReadPairF (w A d X R B W g x b : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (exQ (groundLabelTagF (l5 x) (l4 (Fin.last n)) (l3 (Fin.last (n+1)))
    (Fin.last (n+2)).castSucc.castSucc ⊓ (pairCodeF (l5 b) (Fin.last (n+3)).castSucc (Fin.last
    (n+4)) ⊓ groundLabelReadCenterF (l5 w) (l5 A) (l5 d) (l5 X) (l5 R) (l5 B) (l5 W) (l5 g) (l4
    (Fin.last n)) (l3 (Fin.last (n+1))) (Fin.last (n+3)).castSucc (Fin.last (n+4))))))))

theorem realize_groundLabelReadPair (w A d X R B W g x b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelReadPairF w A d X R B W g x b).Realize env vec ↔ groundLabelReadPair (vec w) (vec
      A) (vec d) (vec X) (vec R) (vec B) (vec W) (vec g) (vec x) (vec b) := by
  simp only [groundLabelReadPairF, groundLabelReadPair, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_groundLabelTag, realize_pairCode,
    realize_groundLabelReadCenter, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelReadNext (J D H R B W h P C I k j y : M) : Prop :=
  groundLabelNext J D H D P C k j y ∧ ∀ Q t, groundLabelTag y Q t k → groundLabelBarrier R B W h I
    k j Q

def groundLabelReadNextF (J D H R B W h P C I k j y : Fin n) : Code n :=
  groundLabelNextF J D H D P C k j y ⊓ allQ (allQ (impQ (groundLabelTagF y.castSucc.castSucc
    (Fin.last n).castSucc (Fin.last (n+1)) k.castSucc.castSucc) (groundLabelBarrierF
    R.castSucc.castSucc B.castSucc.castSucc W.castSucc.castSucc h.castSucc.castSucc
    I.castSucc.castSucc k.castSucc.castSucc j.castSucc.castSucc (Fin.last n).castSucc)))

theorem realize_groundLabelReadNext (J D H R B W h P C I k j y : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelReadNextF J D H R B W h P C I k j y).Realize env vec ↔ groundLabelReadNext (vec J)
      (vec D) (vec H) (vec R) (vec B) (vec W) (vec h) (vec P) (vec C) (vec I) (vec k) (vec j) (vec
      y) := by
  simp only [groundLabelReadNextF, groundLabelReadNext, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_groundLabelNext,
    realize_groundLabelTag, realize_groundLabelBarrier, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelReadRow (w S J D H R B W h U x b : M) : Prop :=
  ∃ P v i C I k f, groundLabelTag x P v i ∧ atomLookup U x C I ∧ isSuccessor i k ∧ pairCode b C f
    ∧ functionGraph f w S ∧ ∀ j y, graphAt f j y → groundLabelReadNext J D H R B W h P C I k j y

def groundLabelReadRowF (w S J D H R B W h U x b : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  let l6 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l7 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l8 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let l9 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (exQ (exQ (exQ (groundLabelTagF (l7 x) (l6 (Fin.last n)) (l5 (Fin.last
    (n+1))) (l4 (Fin.last (n+2))) ⊓ (atomLookupF (l7 U) (l7 x) (l3 (Fin.last (n+3))) (Fin.last
    (n+4)).castSucc.castSucc ⊓ (isSuccessorF (l4 (Fin.last (n+2))) (Fin.last (n+5)).castSucc ⊓
    (pairCodeF (l7 b) (l3 (Fin.last (n+3))) (Fin.last (n+6)) ⊓ (functionGraphF (Fin.last (n+6))
    (l7 w) (l7 S) ⊓ allQ (allQ (impQ (graphAtF (Fin.last (n+6)).castSucc.castSucc (Fin.last
    (n+7)).castSucc (Fin.last (n+8))) (groundLabelReadNextF (l9 J) (l9 D) (l9 H) (l9 R) (l9 B) (l9
    W) (l9 h) (l8 (Fin.last n)) (l5 (Fin.last (n+3))) (l4 (Fin.last (n+4))) (l3 (Fin.last (n+5)))
    (Fin.last (n+7)).castSucc (Fin.last (n+8))))))))))))))))

theorem realize_groundLabelReadRow (w S J D H R B W h U x b : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelReadRowF w S J D H R B W h U x b).Realize env vec ↔ groundLabelReadRow (vec w)
      (vec S) (vec J) (vec D) (vec H) (vec R) (vec B) (vec W) (vec h) (vec U) (vec x) (vec b) :=
      by
  simp only [groundLabelReadRowF, groundLabelReadRow, exQ, allQ, impQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_groundLabelTag, realize_atomLookup, realize_isSuccessor, realize_pairCode,
    realize_functionGraph, realize_graphAt, realize_groundLabelReadNext, Fin.snoc_last,
    Fin.snoc_castSucc]

def groundLabelNarrow (w A d X D R : M) : Prop :=
  ∀ P, belongs P D → ∀ B W, groundDecisionTable R P w B W → groundFiniteRows R P w B W →
    ∀ g v, groundWidth w g → groundLabelRequest w A v →
      ∃ C I, groundLabelReadCenter w A d X R B W g P v C I

variable [M ⊨ ZFC.theory]
  {w A d X D R H E S J L F C P Q V G v j k s t x y f b i z U e g h B W r a c I : M}

theorem groundWidth.cut (hw : omegaSet w) (hh : groundWidth w h)
    (hk : belongs k w) (hj : belongs j w) :
    ∃ N, belongs N w ∧ ∀ i b, graphAt h i b →
      (¬ belongs k b ∨ ¬ belongs j b) → belongs i N := by
  obtain ⟨l,hl,hkl,hjl⟩ := hw.bound_step hk hj
  obtain ⟨l',hl',hs⟩ := hw.1.2 _ hl
  obtain ⟨N,hN,he⟩ := hh.2.2 l' hl'
  refine ⟨N,hN,?_⟩
  intro i b hi hbad
  by_contra hin
  have hsb := he i b hi hin
  refine hbad.elim (fun h' => h' (hsb k ?_))
    (fun h' => h' (hsb j ((hs _).mpr (.inl hjl))))
  rcases ground_ordinal_compare (hw.member_ordinal hk) (hw.member_ordinal hl)
      with hlt | heq | hgt
  · exact (hs k).mpr (.inl hlt)
  · exact (hs k).mpr (.inr heq)
  · exact (ground_not_self _ (hkl _ hgt)).elim

theorem groundLabelReadCenter.child (ho : groundLabelOrder w A d X D R)
    (ht : groundDecisionTable R P w B W) (hp : belongs P D)
    (hv : groundLabelRequest w A v) (hc : groundLabelReadCenter w A d X R B W g P v C I)
    (hh : groundWidth w h) (hk : belongs k w) (hs : groundFiniteSequence s w w)
    (hj : belongs j w) :
    ∃ Q, graphAt R Q P ∧ groundLabelApproach C s j Q ∧ groundLabelBarrier R B W h I k j Q := by
  have hw := ho.1.1
  obtain ⟨x,hx,hxs⟩ : ∃ x, belongs x C ∧ (groundLabelHits C s → isSubset s x) := by
    by_cases hex : groundLabelHits C s
    · obtain ⟨x,hx,hxs⟩ := hex
      exact ⟨x,hx,fun _ => hxs⟩
    · obtain ⟨x,hx⟩ := hc.1.nonempty ho.1 ((ho.2.1 _).mp hp) hv
      exact ⟨x,hx,fun he => (hex he).elim⟩
  obtain ⟨y,hy,hy'⟩ := hc.2.2 x hx
  obtain ⟨l,hl,hs⟩ := hs
  obtain ⟨m,hm,hjm,hlm⟩ := hw.bound_step hj hl
  obtain ⟨N,hN,htail⟩ := hh.cut hw hk hj
  obtain ⟨n,hn,hmn,hNn⟩ := hw.bound_step hm hN
  obtain ⟨Q,hq,hxy,hr⟩ := hy.2.2 n hn
  refine ⟨Q,hq,⟨?_,?_⟩,?_⟩
  · exact fun z hz => ⟨x,hx,fun u hu => hxy z hz u (hmn _ (hjm _ hu))⟩
  · intro hhit z hz
    have hln := hmn l hlm
    have hzx : samePrefix z x l :=
      fun u hu => (hxy z hz).symm _ ((hw.member_ordinal hn).1 _ hln _ hu)
    exact hzx.subset_graph hs (hxs hhit)
  · intro i b hib hbad r a hd V hV
    have hi := functionOn.domain (f := h) (A := w) ⟨w,hh.1⟩ hib
    have hin := (hw.member_ordinal hn).1 _ hNn _ (htail _ _ hib hbad)
    exact hy' _ _ _ (hr.trap ho.order.preorder ht hq hy.2.1.1 hi hin hd) hV

theorem groundFiniteRows.strengthen (ho : preorderOn D R) (hp : graphAt R Q P)
    (h : groundFiniteRows R P w B W) : groundFiniteRows R Q w B W := by
  intro i hi V hv
  obtain ⟨Y,hY,_⟩ := ground_possibilities R P B W i
  exact (h _ hi _ hY).of_subset (hv.mono ho hp hY)

end Michael.Internal
