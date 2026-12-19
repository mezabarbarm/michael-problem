module

public import Michael.Forcing.GroundDecisionBounds
public import Michael.Forcing.GroundSequences

/-!
# The Laver property as an internal statement on decision tables

Every input row has a finite alphabet. A strengthening restricts the
remaining values to a set admitting an injection into the corresponding
digit of the given width function. All data, including the slalom, are
sets of the model.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundWidth (w f : M) : Prop :=
  functionGraph f w w ∧ (∀ i a, graphAt f i a → ¬ isEmptySet a) ∧ ∀ a, belongs a w → ∃ N, belongs
    N w ∧ ∀ i b, graphAt f i b → ¬ belongs i N → isSubset a b

def groundWidthF (w f : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  functionGraphF f w w ⊓ (allQ (allQ (impQ (graphAtF f.castSucc.castSucc (Fin.last n).castSucc
    (Fin.last (n+1))) (notQ (isEmptySetF (Fin.last (n+1)))))) ⊓ allQ (impQ (belongsF (Fin.last n)
    w.castSucc) (exQ (belongsF (Fin.last (n+1)) w.castSucc.castSucc ⊓ allQ (allQ (impQ (graphAtF
    (l4 f) (Fin.last (n+2)).castSucc (Fin.last (n+3))) (impQ (notQ (belongsF (Fin.last
    (n+2)).castSucc (Fin.last (n+1)).castSucc.castSucc)) (isSubsetF (l3 (Fin.last n)) (Fin.last
    (n+3))))))))))

theorem realize_groundWidth (w f : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundWidthF w f).Realize env vec ↔ groundWidth (vec w) (vec f) := by
  simp only [groundWidthF, groundWidth, allQ, impQ, notQ, exQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, realize_functionGraph, realize_graphAt, realize_isEmptySet,
    realize_belongs, realize_isSubset, Fin.snoc_last, Fin.snoc_castSucc]

def groundFiniteRows (R p w B W : M) : Prop :=
  ∀ i, belongs i w → ∀ D, groundPossibilities R p B W i D → groundFinite D w

def groundFiniteRowsF (R p w B W : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) w.castSucc) (allQ (impQ (groundPossibilitiesF
    R.castSucc.castSucc p.castSucc.castSucc B.castSucc.castSucc W.castSucc.castSucc (Fin.last
    n).castSucc (Fin.last (n+1))) (groundFiniteF (Fin.last (n+1)) w.castSucc.castSucc))))

theorem realize_groundFiniteRows (R p w B W : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundFiniteRowsF R p w B W).Realize env vec ↔ groundFiniteRows (vec R) (vec p) (vec w) (vec
      B) (vec W) := by
  simp only [groundFiniteRowsF, groundFiniteRows, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_belongs, realize_groundPossibilities,
    realize_groundFinite, Fin.snoc_last, Fin.snoc_castSucc]

def groundThinRows (R q w B W f : M) : Prop :=
  ∀ i, belongs i w → ∀ a, graphAt f i a → ∀ D, groundPossibilities R q B W i D → embeds D a

def groundThinRowsF (R q w B W f : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) w.castSucc) (allQ (impQ (graphAtF f.castSucc.castSucc
    (Fin.last n).castSucc (Fin.last (n+1))) (allQ (impQ (groundPossibilitiesF (l3 R) (l3 q) (l3 B)
    (l3 W) (Fin.last n).castSucc.castSucc (Fin.last (n+2))) (embedsF (Fin.last (n+2)) (Fin.last
    (n+1)).castSucc))))))

theorem realize_groundThinRows (R q w B W f : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundThinRowsF R q w B W f).Realize env vec ↔ groundThinRows (vec R) (vec q) (vec w) (vec B)
      (vec W) (vec f) := by
  simp only [groundThinRowsF, groundThinRows, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_belongs, realize_graphAt, realize_groundPossibilities,
    realize_embeds, Fin.snoc_last, Fin.snoc_castSucc]

def groundLaver (P R w : M) : Prop :=
  ∀ p, belongs p P → ∀ B W, groundDecisionTable R p w B W → groundFiniteRows R p w B W → ∀ f,
    groundWidth w f → ∃ q, graphAt R q p ∧ groundThinRows R q w B W f

def groundLaverF (P R w : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  let l5 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) P.castSucc) (allQ (allQ (impQ (groundDecisionTableF (l3 R)
    (Fin.last n).castSucc.castSucc (l3 w) (Fin.last (n+1)).castSucc (Fin.last (n+2))) (impQ
    (groundFiniteRowsF (l3 R) (Fin.last n).castSucc.castSucc (l3 w) (Fin.last (n+1)).castSucc
    (Fin.last (n+2))) (allQ (impQ (groundWidthF (l4 w) (Fin.last (n+3))) (exQ (graphAtF (l5 R)
    (Fin.last (n+4)) (l4 (Fin.last n)) ⊓ groundThinRowsF (l5 R) (Fin.last (n+4)) (l5 w) (l3
    (Fin.last (n+1))) (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+3)).castSucc)))))))))

theorem realize_groundLaver (P R w : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLaverF P R w).Realize env vec ↔ groundLaver (vec P) (vec R) (vec w) := by
  simp only [groundLaverF, groundLaver, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_groundDecisionTable, realize_groundFiniteRows, realize_groundWidth,
    realize_graphAt, realize_groundThinRows, Fin.snoc_last, Fin.snoc_castSucc]

def groundSlalom (w f S : M) : Prop :=
  functionOn S w ∧ ∀ i D, graphAt S i D → ∀ a, graphAt f i a → embeds D a

def groundSlalomF (w f S : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  functionOnF S w ⊓ allQ (allQ (impQ (graphAtF S.castSucc.castSucc (Fin.last n).castSucc (Fin.last
    (n+1))) (allQ (impQ (graphAtF (l3 f) (Fin.last n).castSucc.castSucc (Fin.last (n+2))) (embedsF
    (Fin.last (n+1)).castSucc (Fin.last (n+2)))))))

theorem realize_groundSlalom (w f S : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundSlalomF w f S).Realize env vec ↔ groundSlalom (vec w) (vec f) (vec S) := by
  simp only [groundSlalomF, groundSlalom, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_functionOn, realize_graphAt,
    realize_embeds, Fin.snoc_last, Fin.snoc_castSucc]

variable {P R w p q B W f S i D E : M}

theorem groundPossibilities.subset (h : groundPossibilities R p B W i D) : isSubset D B := by
  intro y hy
  obtain ⟨_,_,hb,_⟩ := (h y).mp hy
  exact hb

theorem groundPossibilities.mono (ho : preorderOn P R) (hq : graphAt R q p)
    (hd : groundPossibilities R q B W i D) (he : groundPossibilities R p B W i E) :
    isSubset D E := by
  intro y hy
  obtain ⟨r,hr,hy⟩ := (hd _).mp hy
  exact (he _).mpr ⟨r,ho.2.2 _ _ _ hr hq,hy⟩

theorem groundThinRows.mono (ho : preorderOn P R) (hq : graphAt R q p)
    (h : groundThinRows R p w B W f) [M ⊨ ZFC.theory] : groundThinRows R q w B W f := by
  intro i hi a ha D hd
  obtain ⟨E,he,_⟩ := ground_possibilities R p B W i
  exact embeds.of_subset (hd.mono ho hq he) (h i hi a ha E he)

theorem groundThinRows.of_cover (hs : groundSlalom w f S)
    (hc : ∀ i, belongs i w → ∀ r y, groundDecision R q B W i r y →
      ∀ D, graphAt S i D → belongs y D) [M ⊨ ZFC.theory] :
    groundThinRows R q w B W f := by
  intro i hi a ha E he
  obtain ⟨D,hd,_⟩ := hs.1.entry hi
  apply embeds.of_subset _ (hs.2 _ _ hd _ ha)
  intro y hy
  obtain ⟨r,hr⟩ := (he _).mp hy
  exact hc i hi r y hr D hd

variable [M ⊨ ZFC.theory]

theorem groundThinRows.slalom (h : groundThinRows R q w B W f) :
    ∃ S, groundSlalom w f S ∧ ∀ i D, graphAt S i D → groundPossibilities R q B W i D := by
  obtain ⟨Y,S,hS,he⟩ := ground_function w
    (groundPossibilitiesF 0 1 2 3 4 5) ![R,q,B,W] (by
      intro i _
      simp only [realize_groundPossibilities]
      exact ground_possibilities R q B W i)
  simp only [realize_groundPossibilities] at he
  have hf : functionOn S w := ⟨Y,hS.1⟩
  have hh (i D : M) (hd : graphAt S i D) : groundPossibilities R q B W i D :=
    (he _ (hf.domain hd) _).mp hd
  exact ⟨S,⟨hf,fun i D hd a ha => h i (hf.domain hd) a ha _ (hh i D hd)⟩,hh⟩

theorem groundLaver.slalom (h : groundLaver P R w) (hp : belongs p P)
    (ht : groundDecisionTable R p w B W) (hr : groundFiniteRows R p w B W)
    (hf : groundWidth w f) :
    ∃ q S, graphAt R q p ∧ groundSlalom w f S ∧ ∀ i D, graphAt S i D →
      groundPossibilities R q B W i D := by
  obtain ⟨q,hq,hq'⟩ := h p hp B W ht hr f hf
  obtain ⟨S,hs,he⟩ := hq'.slalom
  exact ⟨q,S,hq,hs,he⟩

end Michael.Internal
