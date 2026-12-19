module

public import Michael.Forcing.GroundReplacement

/-!
# Bounded recursion in a prescribed model of ZFC

For a transitive domain A, a bound B, and a fixed formula φ(i,g,y)
with parameters, suppose each function g from i to B gives a unique
y in B for i in A. We construct the graph of the recursive function
inside the model. Collection of all justified partial entries is by
Separation on the bounded product A × B. Internal Foundation proves
both functionality and totality. In particular this works when A is
an ordinal of a model with externally ill-founded membership.

For an iteration, the bound B and the formula implementing the next
comparison table must still be supplied and verified in that model.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n m : ℕ}

/-- Replace the variables used by a fixed formula with specified variables
of a larger or differently ordered context. -/
def groundReindex (φ : Code n) (b : Fin n → Fin m) : Code m :=
  _root_.FirstOrder.Language.BoundedFormula.relabel (n := m) (Sum.map id b) φ.toFormula

theorem realize_groundReindex (φ : Code n) (b : Fin n → Fin m)
    (a : Empty → M) (v : Fin m → M) :
    (groundReindex φ b).Realize a v ↔ φ.Realize a (v ∘ b) := by
  unfold groundReindex
  rw [BoundedFormula.realize_relabel]
  simp only [Subsingleton.elim (_ ∘ (Fin.natAdd m : Fin 0 → Fin m)) default]
  rw [← Formula.Realize, BoundedFormula.realize_toFormula]
  apply Iff.of_eq
  congr 1

/-- The last three variables of φ represent an index, the function on its
predecessors and the value at that index, in that order. -/
def groundStep (φ : Code (n+3)) (v : Fin n → M) (i g y : M) : Prop :=
  φ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc v i) g) y)

/-- The graph g used at i is the restriction of F to i. -/
def groundSolution (A B : M) (φ : Code (n+3)) (v : Fin n → M) (F : M) : Prop :=
  functionGraph F A B ∧ ∀ i y, graphAt F i y →
    ∃ g, functionGraph g i B ∧ isSubset g F ∧ groundStep φ v i g y

private def justified (A B : M) (φ : Code (n+3)) (v : Fin n → M) (f : M) : Prop :=
  ∀ i y, graphAt f i y → belongs i A ∧ belongs y B ∧
    ∃ g, functionGraph g i B ∧ isSubset g f ∧ groundStep φ v i g y

private def justifiedF (φ : Code (n+3)) (b : Fin n → Fin m) (A B f : Fin m) : Code m :=
  let i := (Fin.last m).castSucc
  let y := Fin.last (m+1)
  let g := Fin.last (m+2)
  let b' := fun k => (b k).castSucc.castSucc.castSucc
  allQ (allQ (impQ (graphAtF f.castSucc.castSucc i y)
    (belongsF i A.castSucc.castSucc ⊓ (belongsF y B.castSucc.castSucc ⊓
      exQ (functionGraphF g i.castSucc B.castSucc.castSucc.castSucc ⊓
        (isSubsetF g f.castSucc.castSucc.castSucc ⊓
          groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b' i.castSucc) g) y.castSucc)))))))

private theorem realize_justified (φ : Code (n+3)) (b : Fin n → Fin m)
    (A B f : Fin m) (a : Empty → M) (v : Fin m → M) :
    (justifiedF φ b A B f).Realize a v ↔ justified (v A) (v B) φ (v ∘ b) (v f) := by
  simp only [justifiedF, justified, groundStep, allQ, exQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_graphAt, realize_belongs, realize_functionGraph, realize_isSubset,
    realize_groundReindex, Fin.comp_snoc, Fin.snoc_last, Fin.snoc_castSucc]
  have ha : a = default := Subsingleton.elim _ _
  subst a
  simp only [Function.comp_def, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {A B F f g i y : M} {φ : Code (n+3)} {v : Fin n → M}

private theorem all_justified_entries (A B : M) (φ : Code (n+3)) (v : Fin n → M) :
    ∃ F, ∀ p, belongs p F ↔ ∃ i, belongs i A ∧ ∃ y, belongs y B ∧
      (∃ f, justified A B φ v f ∧ graphAt f i y) ∧ pairCode p i y := by
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc
  let ψ : Code (n+4) := exQ (justifiedF φ b (Fin.last n).castSucc.castSucc.castSucc.castSucc
    (Fin.last (n+1)).castSucc.castSucc.castSucc (Fin.last (n+4)) ⊓
    graphAtF (Fin.last (n+4)) (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+3)).castSucc)
  let w : Fin (n+2) → M := Fin.snoc (Fin.snoc v A) B
  obtain ⟨F,hF⟩ := ground_graph A B ψ w
  refine ⟨F,fun p => ?_⟩
  simp only [hF, ψ, w, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_justified, realize_graphAt, Fin.snoc_last, Fin.snoc_castSucc]
  have hb (j z d : M) : Fin.snoc (Fin.snoc (Fin.snoc w j) z) d ∘ b = v := by
    funext k
    simp only [b, w, Function.comp_apply, Fin.snoc_castSucc]
  simp only [w] at hb
  simp only [hb]


private def fullRelation (A B : M) (φ : Code (n+3)) (v : Fin n → M) (F : M) : Prop :=
  ∀ p, belongs p F ↔ ∃ i, belongs i A ∧ ∃ y, belongs y B ∧
      (∃ f, justified A B φ v f ∧ graphAt f i y) ∧ pairCode p i y

private theorem fullRelation.maximal (hF : fullRelation A B φ v F)
    (hf : justified A B φ v f) (hi : graphAt f i y) : graphAt F i y := by
  obtain ⟨hiA,hyB,_⟩ := hf _ _ hi
  obtain ⟨q,hq⟩ := pairCode_exists i y
  exact ⟨q,(hF q).mpr ⟨i,hiA,y,hyB,⟨f,hf,hi⟩,hq⟩,hq⟩

private theorem fullRelation.valid (hF : fullRelation A B φ v F) : justified A B φ v F := by
  rintro i y ⟨q,hq,hiy⟩
  obtain ⟨j,hj,z,hz,⟨f,hf,hfz⟩,hpair⟩ := (hF q).mp hq
  obtain ⟨rfl,rfl⟩ := hiy.inj hpair
  obtain ⟨g,hg,hgf,hstep⟩ := (hf _ _ hfz).2.2
  refine ⟨hj,hz,g,hg,?_,hstep⟩
  intro p hp
  obtain ⟨k,_,u,_,hku⟩ := hg.1 _ hp
  exact (graphAt_iff hku F).mp (hF.maximal hf ⟨p,hgf p hp,hku⟩)

private theorem fullRelation.add (hF : fullRelation A B φ v F)
    (hi : belongs i A) (hy : belongs y B)
    (hg : functionGraph g i B) (hgF : isSubset g F)
    (hstep : groundStep φ v i g y) : graphAt F i y := by
  obtain ⟨q,hq⟩ := pairCode_exists i y
  obtain ⟨d,hd⟩ := doubleton_exists q q
  obtain ⟨H,hH⟩ := ground_union₂ F d
  have keep {u : M} (hu : isSubset u F) : isSubset u H :=
    fun r hr => (hH r).mpr (.inl (hu r hr))
  have he : justified A B φ v H := by
    rintro j z ⟨r,hr,hpair⟩
    rcases (hH r).mp hr with hrF | hrd
    · obtain ⟨hj,hz,u,hu,huF,h⟩ := hF.valid j z ⟨r,hrF,hpair⟩
      exact ⟨hj,hz,u,hu,keep huF,h⟩
    · obtain rfl := (singleton_iff.mpr hd r).mp hrd
      obtain ⟨rfl,rfl⟩ := hq.inj hpair
      exact ⟨hi,hy,g,hg,keep hgF,hstep⟩
  exact hF.maximal he ⟨q,(hH q).mpr (.inr ((hd q).mpr (.inl rfl))),hq⟩

private theorem subgraph_inclusion {H : M} (hg : functionGraph g i B) (hh : functionGraph H i B)
    (hgF : isSubset g F) (hhF : isSubset H F)
    (huniq : ∀ j, belongs j i → ∀ y z, graphAt F j y → graphAt F j z → y = z) :
    isSubset g H := by
  intro p hp
  obtain ⟨j,hj,y,_,hpair⟩ := hg.1 _ hp
  obtain ⟨z,_,hz,_⟩ := hh.2 _ hj
  have hFy : graphAt F j y := ⟨p,hgF _ hp,hpair⟩
  have hFz : graphAt F j z := by
    obtain ⟨r,hr,hrp⟩ := hz
    exact ⟨r,hhF r hr,hrp⟩
  obtain rfl := huniq _ hj _ _ hFy hFz
  exact (graphAt_iff hpair H).mp hz

private theorem justified.functional (hF : justified A B φ v F)
    (hA : transitiveSet A)
    (hstep : ∀ i, belongs i A → ∀ g, functionGraph g i B →
      ∃! y, belongs y B ∧ groundStep φ v i g y) :
    ∀ i y z, graphAt F i y → graphAt F i z → y = z := by
  obtain ⟨D,hD⟩ := ground_separate A
    (exQ (exQ (graphAtF 0 1 2 ⊓ (graphAtF 0 1 3 ⊓ notQ (sameF 2 3))))) ![F]
  have hd (i : M) : belongs i D ↔ belongs i A ∧
      ∃ y z, graphAt F i y ∧ graphAt F i z ∧ y ≠ z := by
    simp only [hD, exQ, notQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_graphAt, realize_same]
    rfl
  intro j y z hjy hjz
  by_contra hne
  have hneD : ∃ d, belongs d D := ⟨j,(hd j).mpr ⟨(hF _ _ hjy).1,y,z,hjy,hjz,hne⟩⟩
  obtain ⟨i,hi,hmin⟩ := ground_minimal hneD
  obtain ⟨hiA,u,w,hu,hw,huw⟩ := (hd i).mp hi
  have un : ∀ k, belongs k i → ∀ a b, graphAt F k a → graphAt F k b → a = b := by
    intro k hk a b ha hb
    by_contra hn
    exact hmin _ hk ((hd k).mpr ⟨hA i hiA k hk,a,b,ha,hb,hn⟩)
  obtain ⟨_,huB,g,hg,hgF,hgu⟩ := hF _ _ hu
  obtain ⟨_,hwB,l,hl,hlF,hlw⟩ := hF _ _ hw
  have he : g = l := extensionality fun p =>
    ⟨subgraph_inclusion hg hl hgF hlF un p,subgraph_inclusion hl hg hlF hgF un p⟩
  subst l
  exact huw ((hstep _ hiA g hg).unique ⟨huB,hgu⟩ ⟨hwB,hlw⟩)


/-- Restrict a graph to a part of its domain on which totality and
functionality have been proved. The restriction is a set of the model. -/
theorem ground_graph_restrict (F i B : M)
    (hi : ∀ j, belongs j i → ∃ y, belongs y B ∧ graphAt F j y)
    (hu : ∀ j, belongs j i → ∀ y z, graphAt F j y → graphAt F j z → y = z) :
    ∃ g, functionGraph g i B ∧ isSubset g F := by
  obtain ⟨g,hg⟩ := ground_graph i B (graphAtF 0 1 2) ![F]
  have hgp (p : M) : belongs p g ↔
      ∃ j, belongs j i ∧ ∃ y, belongs y B ∧ graphAt F j y ∧ pairCode p j y := by
    simp only [hg,realize_graphAt]
    rfl
  have hgF : isSubset g F := by
    intro p hp
    obtain ⟨j,_,y,_,hy,hpair⟩ := (hgp p).mp hp
    exact (graphAt_iff hpair F).mp hy
  refine ⟨g,⟨?_,?_⟩,hgF⟩
  · intro p hp
    obtain ⟨j,hj,y,hy,_,hpair⟩ := (hgp p).mp hp
    exact ⟨j,hj,y,hy,hpair⟩
  · intro j hj
    obtain ⟨y,hy,hFy⟩ := hi j hj
    obtain ⟨p,hp⟩ := pairCode_exists j y
    refine ⟨y,hy,⟨p,(hgp p).mpr ⟨j,hj,y,hy,hFy,hp⟩,hp⟩,?_⟩
    rintro z ⟨q,hq,hpair⟩
    exact hu j hj z y ⟨q,hgF q hq,hpair⟩ hFy

private theorem fullRelation.total (hF : fullRelation A B φ v F)
    (hA : transitiveSet A)
    (hstep : ∀ i, belongs i A → ∀ g, functionGraph g i B →
      ∃! y, belongs y B ∧ groundStep φ v i g y) :
    functionGraph F A B := by
  have hv := hF.valid
  have hu := hv.functional hA hstep
  constructor
  · intro p hp
    obtain ⟨i,hi,y,hy,_,hpair⟩ := (hF p).mp hp
    exact ⟨i,hi,y,hy,hpair⟩
  intro j hj
  suffices ∃ y, graphAt F j y by
    obtain ⟨y,hy⟩ := this
    exact ⟨y,(hv _ _ hy).2.1,hy,fun z hz => hu j z y hz hy⟩
  by_contra hn
  obtain ⟨D,hD⟩ := ground_separate A (notQ (exQ (graphAtF 0 1 2))) ![F]
  have hd (i : M) : belongs i D ↔ belongs i A ∧ ¬∃ y, graphAt F i y := by
    simp only [hD, notQ, exQ, BoundedFormula.realize_not, BoundedFormula.realize_ex,
      realize_graphAt]
    rfl
  obtain ⟨i,hi,hmin⟩ := ground_minimal (show ∃ i, belongs i D from ⟨j,(hd j).mpr ⟨hj,hn⟩⟩)
  obtain ⟨hiA,hiF⟩ := (hd i).mp hi
  have hs : ∀ k, belongs k i → ∃ y, belongs y B ∧ graphAt F k y := by
    intro k hk
    have hky : ∃ y, graphAt F k y := by
      by_contra hbad
      exact hmin _ hk ((hd k).mpr ⟨hA _ hiA _ hk,hbad⟩)
    obtain ⟨y,hy⟩ := hky
    exact ⟨y,(hv _ _ hy).2.1,hy⟩
  obtain ⟨g,hg,hgF⟩ := ground_graph_restrict F i B hs (fun k _ => hu k)
  obtain ⟨y,⟨hy,hstep'⟩,_⟩ := hstep i hiA g hg
  exact hiF ⟨y,hF.add hiA hy hg hgF hstep'⟩

private theorem groundSolution.valid (h : groundSolution A B φ v f) : justified A B φ v f := by
  intro i y hi
  have hs := h.2 i y hi
  obtain ⟨p,hp,hiy⟩ := hi
  obtain ⟨j,hj,z,hz,hpair⟩ := h.1.1 p hp
  obtain ⟨rfl,rfl⟩ := hiy.inj hpair
  exact ⟨hj,hz,hs⟩

/-- Bounded recursion on an internal transitive set. The step rule is a
first-order formula with parameters v. Both the resulting function and
each of its restrictions are elements of the given structure. -/
theorem ground_bounded_recursion (A B : M) (hA : transitiveSet A)
    (φ : Code (n+3)) (v : Fin n → M)
    (hstep : ∀ i, belongs i A → ∀ g, functionGraph g i B →
      ∃! y, belongs y B ∧ groundStep φ v i g y) :
    ∃! F, groundSolution A B φ v F := by
  obtain ⟨F,hF⟩ := all_justified_entries A B φ v
  have h : fullRelation A B φ v F := hF
  have htot := h.total hA hstep
  refine ⟨F,⟨htot,fun i y hi => (h.valid i y hi).2.2⟩,?_⟩
  intro f hf
  have hv := hf.valid
  have hinc : isSubset f F := by
    intro p hp
    obtain ⟨i,_,y,_,hpair⟩ := hf.1.1 p hp
    exact (graphAt_iff hpair F).mp (h.maximal hv ⟨p,hp,hpair⟩)
  have hu := h.valid.functional hA hstep
  have hback := subgraph_inclusion htot hf.1 (fun _ => id) hinc (fun i _ => hu i)
  exact extensionality fun p => ⟨hinc p,hback p⟩


/-- Read the recursive equation at any index, using the unique graph
of the restriction to its predecessors. -/
theorem groundSolution.prefix (h : groundSolution A B φ v F) (hA : transitiveSet A)
    (hi : belongs i A) :
    ∃! g, functionGraph g i B ∧ isSubset g F ∧
      ∀ y, graphAt F i y → groundStep φ v i g y := by
  obtain ⟨y,_,hy,hun⟩ := h.1.2 i hi
  obtain ⟨g,hg,hgF,hs⟩ := h.2 i y hy
  refine ⟨g,⟨hg,hgF,fun z hz => (hun z hz).symm ▸ hs⟩,?_⟩
  rintro f ⟨hf,hfF,_⟩
  have hu : ∀ j, belongs j i → ∀ a b, graphAt F j a → graphAt F j b → a = b := by
    intro j hj a b ha hb
    obtain ⟨_,_,_,hu⟩ := h.1.2 j (hA i hi j hj)
    exact (hu _ ha).trans (hu _ hb).symm
  exact extensionality fun p =>
    ⟨subgraph_inclusion hf hg hfF hgF hu p,subgraph_inclusion hg hf hgF hfF hu p⟩

end Michael.Internal
