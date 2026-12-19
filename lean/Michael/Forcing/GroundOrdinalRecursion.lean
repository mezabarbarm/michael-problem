module

public import Michael.Forcing.GroundRecursion
public import Michael.Forcing.GroundFormulaImage

/-!
# Recursion without a preassigned range on an internal ordinal

Each candidate value is justified by a graph in the prescribed model.
No condition bounds the set of all candidate values in advance.
Foundation eliminates disagreements at the least possible index. The
exact image of the resulting single-valued relation on an initial segment
gives its graph by Collection and Separation. A second application of
Foundation excludes any index with no candidate value.

The step is a first-order formula with parameters. It need only be
functional on the function graphs of the given structure.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n m : ℕ}

/-- A function in the model with specified domain and some internal range bound. -/
def functionOn (f A : M) : Prop := ∃ B, functionGraph f A B

def functionOnF (f A : Fin n) : Code n :=
  exQ (functionGraphF f.castSucc A.castSucc (Fin.last n))

theorem realize_functionOn (f A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (functionOnF f A).Realize a v ↔ functionOn (v f) (v A) := by
  simp only [functionOnF, functionOn, exQ, BoundedFormula.realize_ex,
    realize_functionGraph, Fin.snoc_last, Fin.snoc_castSucc]

/-- Every entry is licensed by the step applied to a function graph on its
predecessors contained in the same relation. -/
def recursiveEntries (φ : Code (n+3)) (v : Fin n → M) (f : M) : Prop :=
  ∀ i y, graphAt f i y → ∃ g, functionOn g i ∧ isSubset g f ∧ groundStep φ v i g y

def recursiveEntriesF (φ : Code (n+3)) (b : Fin n → Fin m) (f : Fin m) : Code m :=
  let i := (Fin.last m).castSucc
  let y := Fin.last (m+1)
  let g := Fin.last (m+2)
  let b' := fun k => (b k).castSucc.castSucc.castSucc
  allQ (allQ (impQ (graphAtF f.castSucc.castSucc i y)
    (exQ (functionOnF g i.castSucc ⊓
      (isSubsetF g f.castSucc.castSucc.castSucc ⊓
        groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b' i.castSucc) g) y.castSucc))))))

theorem realize_recursiveEntries (φ : Code (n+3)) (b : Fin n → Fin m)
    (f : Fin m) (a : Empty → M) (v : Fin m → M) :
    (recursiveEntriesF φ b f).Realize a v ↔ recursiveEntries φ (v ∘ b) (v f) := by
  simp only [recursiveEntriesF, recursiveEntries, groundStep, allQ, exQ, impQ,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_graphAt, realize_functionOn, realize_isSubset,
    realize_groundReindex, Fin.comp_snoc, Fin.snoc_last, Fin.snoc_castSucc]
  have ha : a = default := Subsingleton.elim _ _
  subst a
  simp only [Function.comp_def, Fin.snoc_castSucc]

private def candidate (φ : Code (n+3)) (v : Fin n → M) (i y : M) : Prop :=
  ∃ f, recursiveEntries φ v f ∧ graphAt f i y

private def candidateF (φ : Code (n+3)) (b : Fin n → Fin m) (i y : Fin m) : Code m :=
  exQ (recursiveEntriesF φ (Fin.castSucc ∘ b) (Fin.last m) ⊓
    graphAtF (Fin.last m) i.castSucc y.castSucc)

private theorem realize_candidate (φ : Code (n+3)) (b : Fin n → Fin m)
    (i y : Fin m) (a : Empty → M) (v : Fin m → M) :
    (candidateF φ b i y).Realize a v ↔ candidate φ (v ∘ b) (v i) (v y) := by
  simp only [candidateF, candidate, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_recursiveEntries, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc, Function.comp_def]

variable [M ⊨ ZFC.theory] {A i f g y : M} {φ : Code (n+3)} {v : Fin n → M}

theorem functionOn.domain (h : functionOn f A) (he : graphAt f i y) : belongs i A := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨p,hp,hpair⟩ := he
  obtain ⟨j,hj,z,_,hjz⟩ := hf.1 p hp
  exact (hpair.inj hjz).1.symm ▸ hj

private theorem candidate_subgraph (hf : functionOn f A) (hg : functionOn g A)
    (hf' : ∀ i y, graphAt f i y → candidate φ v i y)
    (hg' : ∀ i y, graphAt g i y → candidate φ v i y)
    (hu : ∀ i, belongs i A → ∀ y z, candidate φ v i y → candidate φ v i z → y = z) :
    isSubset f g := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  intro p hp
  obtain ⟨i,hi,y,_,hpair⟩ := hf.1 p hp
  obtain ⟨z,_,hz,_⟩ := hg.2 i hi
  obtain rfl := hu i hi y z (hf' _ _ ⟨p,hp,hpair⟩) (hg' _ _ hz)
  exact (graphAt_iff hpair g).mp hz

private theorem candidate_functional (ha : transitiveSet A)
    (hstep : ∀ i, belongs i A → ∀ g, functionOn g i → ∃! y, groundStep φ v i g y) :
    ∀ i, belongs i A → ∀ y z, candidate φ v i y → candidate φ v i z → y = z := by
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let y := (Fin.last (n+1)).castSucc
  let z := Fin.last (n+2)
  obtain ⟨D,hD⟩ := ground_separate A (exQ (exQ (
    candidateF φ b i y ⊓ (candidateF φ b i z ⊓ notQ (sameF y z))))) v
  have hd (j : M) : belongs j D ↔ belongs j A ∧
      ∃ u w, candidate φ v j u ∧ candidate φ v j w ∧ u ≠ w := by
    have hb (u w : M) : Fin.snoc (Fin.snoc (Fin.snoc v j) u) w ∘ b = v := by
      funext k
      simp only [b,Function.comp_apply,Fin.snoc_castSucc]
    simp only [hD, i, y, z, exQ, notQ, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_candidate,
      realize_same, Fin.snoc_last, Fin.snoc_castSucc, hb, ne_eq]
  intro j hj u w hu hw
  by_contra hne
  obtain ⟨k,hk,hmin⟩ := ground_minimal
    (show ∃ k, belongs k D from ⟨j,(hd j).mpr ⟨hj,u,w,hu,hw,hne⟩⟩)
  obtain ⟨hkA,r,s,⟨F,hF,hFr⟩,⟨H,hH,hHs⟩,hne⟩ := (hd k).mp hk
  have un : ∀ l, belongs l k → ∀ a b, candidate φ v l a → candidate φ v l b → a = b := by
    intro l hl a b ha' hb
    by_contra hbad
    exact hmin _ hl ((hd l).mpr ⟨ha _ hkA _ hl,a,b,ha',hb,hbad⟩)
  obtain ⟨f,hf,hfF,hfr⟩ := hF k r hFr
  obtain ⟨g,hg,hgH,hgs⟩ := hH k s hHs
  have hf' : ∀ i y, graphAt f i y → candidate φ v i y := by
    rintro i y ⟨p,hp,hpair⟩
    exact ⟨F,hF,p,hfF _ hp,hpair⟩
  have hg' : ∀ i y, graphAt g i y → candidate φ v i y := by
    rintro i y ⟨p,hp,hpair⟩
    exact ⟨H,hH,p,hgH _ hp,hpair⟩
  have he : f = g := extensionality fun p =>
    ⟨candidate_subgraph hf hg hf' hg' un p,candidate_subgraph hg hf hg' hf' un p⟩
  subst g
  exact hne ((hstep _ hkA f hf).unique hfr hgs)

private theorem candidate_graph (ha : transitiveSet A)
    (hex : ∀ i, belongs i A → ∃! y, candidate φ v i y) :
    ∃ f, functionOn f A ∧ recursiveEntries φ v f := by
  let b := fun k : Fin n => k.castSucc.castSucc
  let ψ := candidateF φ b (Fin.last n).castSucc (Fin.last (n+1))
  have hψ (i y : M) : ψ.Realize default (Fin.snoc (Fin.snoc v i) y) ↔
      candidate φ v i y := by
    have hb : Fin.snoc (Fin.snoc v i) y ∘ b = v := by
      funext k
      simp only [b,Function.comp_apply,Fin.snoc_castSucc]
    simp only [ψ,realize_candidate,Fin.snoc_last,Fin.snoc_castSucc,hb]
  obtain ⟨B,f,hf,hf'⟩ := ground_function A ψ v (fun i hi => by
    simp only [hψ]
    exact hex i hi)
  have hfA : functionOn f A := ⟨B,hf.1⟩
  have he (i : M) (hi : belongs i A) (y : M) :
      graphAt f i y ↔ candidate φ v i y := (hf' i hi y).trans (hψ _ _)
  refine ⟨f,hfA,fun i y hiy => ?_⟩
  have hi := hfA.domain hiy
  obtain ⟨F,hF,hFy⟩ := (he i hi y).mp hiy
  obtain ⟨g,hg,hgF,hgy⟩ := hF i y hFy
  refine ⟨g,hg,?_,hgy⟩
  intro p hp
  obtain ⟨_,hg⟩ := hg
  obtain ⟨j,hj,z,_,hpair⟩ := hg.1 _ hp
  exact (graphAt_iff hpair f).mp ((he j (ha _ hi _ hj) z).mpr ⟨F,hF,p,hgF _ hp,hpair⟩)

private theorem candidate_extend (hf : recursiveEntries φ v f) (hfi : functionOn f i)
    (hs : groundStep φ v i f y) : candidate φ v i y := by
  obtain ⟨q,hq⟩ := pairCode_exists i y
  obtain ⟨D,hD⟩ := doubleton_exists q q
  obtain ⟨F,hF⟩ := ground_union₂ f D
  have sub : isSubset f F := fun p hp => (hF p).mpr (.inl hp)
  refine ⟨F,?_,q,(hF q).mpr (.inr ((hD _).mpr (.inl rfl))),hq⟩
  rintro j z ⟨p,hp,hpair⟩
  rcases (hF p).mp hp with hpf | hpd
  · obtain ⟨g,hg,hgf,hz⟩ := hf j z ⟨p,hpf,hpair⟩
    exact ⟨g,hg,fun r hr => sub r (hgf r hr),hz⟩
  · obtain rfl := (singleton_iff.mpr hD p).mp hpd
    obtain ⟨rfl,rfl⟩ := hq.inj hpair
    exact ⟨f,hfi,sub,hs⟩

private theorem candidates_total (ha : ordinalSet A)
    (hstep : ∀ i, belongs i A → ∀ g, functionOn g i → ∃! y, groundStep φ v i g y) :
    ∀ i, belongs i A → ∃! y, candidate φ v i y := by
  have huniq := candidate_functional ha.1 hstep
  let b := fun k : Fin n => k.castSucc.castSucc
  let ψ := candidateF φ b (Fin.last n).castSucc (Fin.last (n+1))
  obtain ⟨D,hD⟩ := ground_separate A (notQ (exQ ψ)) v
  have hd (i : M) : belongs i D ↔ belongs i A ∧ ¬∃ y, candidate φ v i y := by
    have hb (y : M) : Fin.snoc (Fin.snoc v i) y ∘ b = v := by
      funext k
      simp only [b,Function.comp_apply,Fin.snoc_castSucc]
    simp only [hD,ψ,notQ,exQ,BoundedFormula.realize_not,BoundedFormula.realize_ex,
      realize_candidate,Fin.snoc_last,Fin.snoc_castSucc,hb]
  intro i hi
  suffices ∃ y, candidate φ v i y by
    obtain ⟨y,hy⟩ := this
    exact ⟨y,hy,fun z hz => huniq i hi z y hz hy⟩
  by_contra hn
  obtain ⟨j,hj,hmin⟩ := ground_minimal
    (show ∃ j, belongs j D from ⟨i,(hd i).mpr ⟨hi,hn⟩⟩)
  obtain ⟨hjA,hbad⟩ := (hd j).mp hj
  have hex : ∀ k, belongs k j → ∃! z, candidate φ v k z := by
    intro k hk
    have hkA := ha.1 j hjA k hk
    have he : ∃ z, candidate φ v k z := by
      by_contra hnone
      exact hmin k hk ((hd k).mpr ⟨hkA,hnone⟩)
    obtain ⟨z,hz⟩ := he
    exact ⟨z,hz,fun w hw => huniq _ hkA w z hw hz⟩
  obtain ⟨f,hf,hrec⟩ := candidate_graph (ha.2 j hjA) hex
  obtain ⟨y,hy,_⟩ := hstep j hjA f hf
  exact hbad ⟨y,candidate_extend hrec hf hy⟩

/-- Transfinite recursion over an ordinal of the ground model. No a priori
bound on the outputs is needed. All functions, both those in the step
hypothesis and the unique solution, are graphs belonging to the model. -/
theorem ground_ordinal_recursion (A : M) (ha : ordinalSet A)
    (φ : Code (n+3)) (v : Fin n → M)
    (hstep : ∀ i, belongs i A → ∀ g, functionOn g i → ∃! y, groundStep φ v i g y) :
    ∃! F, functionOn F A ∧ recursiveEntries φ v F := by
  obtain ⟨F,hf,he⟩ := candidate_graph ha.1 (candidates_total ha hstep)
  refine ⟨F,⟨hf,he⟩,?_⟩
  rintro f ⟨hf',he'⟩
  have hu := candidate_functional ha.1 hstep
  have hF : ∀ i y, graphAt F i y → candidate φ v i y := fun _ _ h => ⟨F,he,h⟩
  have hG : ∀ i y, graphAt f i y → candidate φ v i y := fun _ _ h => ⟨f,he',h⟩
  exact extensionality fun p =>
    ⟨candidate_subgraph hf' hf hG hF hu p,candidate_subgraph hf hf' hF hG hu p⟩

end Michael.Internal
