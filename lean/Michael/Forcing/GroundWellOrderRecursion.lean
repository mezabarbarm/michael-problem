module

public import Michael.Forcing.GroundOrdinalRecursion
public import Michael.Forcing.GroundWellOrder

/-!
# Unbounded recursion on an internal well-order

The predecessor sets are defined by a relation R of the structure.
Separation and the least-element property of R replace external
well-foundedness. As for ordinal recursion, a candidate entry has an
internal graph witnessing all the earlier recursive equations.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n m : ℕ}

def groundPredecessors (R i D : M) : Prop :=
  ∀ j, belongs j D ↔ graphAt R j i

def groundPredecessorsF (R i D : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (graphAtF R.castSucc (Fin.last n) i.castSucc))

theorem realize_groundPredecessors (R i D : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundPredecessorsF R i D).Realize a v ↔ groundPredecessors (v R) (v i) (v D) := by
  simp only [groundPredecessorsF, groundPredecessors, allQ, iffQ,
    BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_graphAt, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

/-- For each entry a graph in the model supplies the earlier values. -/
def orderedEntries (R : M) (φ : Code (n+3)) (v : Fin n → M) (f : M) : Prop :=
  ∀ i y, graphAt f i y → ∃ D g, groundPredecessors R i D ∧ functionOn g D ∧
    isSubset g f ∧ groundStep φ v i g y

def orderedEntriesF (φ : Code (n+3)) (b : Fin n → Fin m) (R f : Fin m) : Code m :=
  let i := (Fin.last m).castSucc
  let y := Fin.last (m+1)
  let D := (Fin.last (m+2)).castSucc
  let g := Fin.last (m+3)
  let b' := fun k => (b k).castSucc.castSucc.castSucc.castSucc
  allQ (allQ (impQ (graphAtF f.castSucc.castSucc i y)
    (exQ (exQ (groundPredecessorsF R.castSucc.castSucc.castSucc.castSucc
      i.castSucc.castSucc D ⊓ (functionOnF g D ⊓
      (isSubsetF g f.castSucc.castSucc.castSucc.castSucc ⊓
        groundReindex φ (Fin.snoc (Fin.snoc (Fin.snoc b' i.castSucc.castSucc) g)
          y.castSucc.castSucc))))))))

theorem realize_orderedEntries (φ : Code (n+3)) (b : Fin n → Fin m)
    (R f : Fin m) (a : Empty → M) (v : Fin m → M) :
    (orderedEntriesF φ b R f).Realize a v ↔ orderedEntries (v R) φ (v ∘ b) (v f) := by
  simp only [orderedEntriesF, orderedEntries, groundStep, allQ, exQ, impQ,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_graphAt, realize_groundPredecessors, realize_functionOn,
    realize_isSubset, realize_groundReindex, Fin.comp_snoc, Fin.snoc_last, Fin.snoc_castSucc]
  have ha : a = default := Subsingleton.elim _ _
  subst a
  simp only [Function.comp_def, Fin.snoc_castSucc]

private def entry (R : M) (φ : Code (n+3)) (v : Fin n → M) (i y : M) : Prop :=
  ∃ f, orderedEntries R φ v f ∧ graphAt f i y

private def entryF (φ : Code (n+3)) (b : Fin n → Fin m) (R i y : Fin m) : Code m :=
  exQ (orderedEntriesF φ (Fin.castSucc ∘ b) R.castSucc (Fin.last m) ⊓
    graphAtF (Fin.last m) i.castSucc y.castSucc)

private theorem realize_entry (φ : Code (n+3)) (b : Fin n → Fin m)
    (R i y : Fin m) (a : Empty → M) (v : Fin m → M) :
    (entryF φ b R i y).Realize a v ↔ entry (v R) φ (v ∘ b) (v i) (v y) := by
  simp only [entryF, entry, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_orderedEntries, realize_graphAt, Fin.snoc_last,
    Fin.snoc_castSucc, Function.comp_def]

variable [M ⊨ ZFC.theory] {A R D i f g y : M} {φ : Code (n+3)} {v : Fin n → M}

theorem groundWellOrder.predecessors (h : groundWellOrder A R) (i : M) :
    ∃! D, groundPredecessors R i D := by
  obtain ⟨D,hD⟩ := ground_separate A (graphAtF 0 2 1) ![R,i]
  simp only [realize_graphAt] at hD
  have hd : groundPredecessors R i D := by
    intro j
    exact (hD j).trans ⟨And.right,fun e => ⟨(h.1 _ _ e).1,e⟩⟩
  exact ⟨D,hd,fun E he => extensionality fun j => (he j).trans (hd j).symm⟩

omit [M ⊨ ZFC.theory] in
theorem groundWellOrder.minimal (h : groundWellOrder A R) (hD : isSubset D A)
    (hne : ∃ j, belongs j D) : ∃ j, belongs j D ∧ ∀ k, graphAt R k j → ¬belongs k D := by
  obtain ⟨j,hj,hm⟩ := h.2.2.2 D hD hne
  refine ⟨j,hj,fun k hkj hk => ?_⟩
  have hne' : k ≠ j := by
    rintro rfl
    exact h.2.1 _ hkj
  exact h.2.1 _ (h.2.2.1 _ _ _ (hm _ hk hne') hkj)

private theorem ordered_subgraph (hf : functionOn f A) (hg : functionOn g A)
    (hf' : ∀ i y, graphAt f i y → entry R φ v i y)
    (hg' : ∀ i y, graphAt g i y → entry R φ v i y)
    (hu : ∀ i, belongs i A → ∀ y z, entry R φ v i y → entry R φ v i z → y = z) :
    isSubset f g := by
  obtain ⟨_,hf⟩ := hf
  obtain ⟨_,hg⟩ := hg
  intro p hp
  obtain ⟨i,hi,y,_,hpair⟩ := hf.1 p hp
  obtain ⟨z,_,hz,_⟩ := hg.2 i hi
  obtain rfl := hu i hi y z (hf' _ _ ⟨p,hp,hpair⟩) (hg' _ _ hz)
  exact (graphAt_iff hpair g).mp hz

private theorem ordered_functional (ha : groundWellOrder A R)
    (hstep : ∀ i, belongs i A → ∀ D g, groundPredecessors R i D → functionOn g D →
      ∃! y, groundStep φ v i g y) :
    ∀ i, belongs i A → ∀ y z, entry R φ v i y → entry R φ v i z → y = z := by
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let r := (Fin.last n).castSucc.castSucc.castSucc
  let i := (Fin.last (n+1)).castSucc.castSucc
  let y := (Fin.last (n+2)).castSucc
  let z := Fin.last (n+3)
  obtain ⟨D,hD⟩ := ground_separate A (exQ (exQ (
    entryF φ b r i y ⊓ (entryF φ b r i z ⊓ notQ (sameF y z))))) (Fin.snoc v R)
  have hd (j : M) : belongs j D ↔ belongs j A ∧
      ∃ u w, entry R φ v j u ∧ entry R φ v j w ∧ u ≠ w := by
    have hb (u w : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v R) j) u) w ∘ b = v := by
      funext k
      simp only [b,Function.comp_apply,Fin.snoc_castSucc]
    simp only [hD, i, y, z, r, exQ, notQ, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_entry,
      realize_same, Fin.snoc_last, Fin.snoc_castSucc, hb, ne_eq]
  intro j hj u w hu hw
  by_contra hne
  obtain ⟨k,hk,hmin⟩ := ha.minimal (D := D) (fun j hj => ((hd j).mp hj).1)
    (show ∃ k, belongs k D from ⟨j,(hd j).mpr ⟨hj,u,w,hu,hw,hne⟩⟩)
  obtain ⟨hkA,r,s,⟨F,hF,hFr⟩,⟨H,hH,hHs⟩,hne⟩ := (hd k).mp hk
  have un : ∀ l, graphAt R l k → ∀ a b, entry R φ v l a → entry R φ v l b → a = b := by
    intro l hl a b ha' hb
    by_contra hbad
    exact hmin _ hl ((hd l).mpr ⟨(ha.1 _ _ hl).1,a,b,ha',hb,hbad⟩)
  obtain ⟨D₁,f,hd₁,hf,hfF,hfr⟩ := hF k r hFr
  obtain ⟨D₂,g,hd₂,hg,hgH,hgs⟩ := hH k s hHs
  have heD : D₁ = D₂ := extensionality fun j => (hd₁ j).trans (hd₂ j).symm
  subst D₂
  have uniq := fun j (hj : belongs j D₁) => un j ((hd₁ j).mp hj)
  have hf' : ∀ i y, graphAt f i y → entry R φ v i y := by
    rintro i y ⟨p,hp,hpair⟩
    exact ⟨F,hF,p,hfF _ hp,hpair⟩
  have hg' : ∀ i y, graphAt g i y → entry R φ v i y := by
    rintro i y ⟨p,hp,hpair⟩
    exact ⟨H,hH,p,hgH _ hp,hpair⟩
  have he : f = g := extensionality fun p =>
    ⟨ordered_subgraph hf hg hf' hg' uniq p,ordered_subgraph hg hf hg' hf' uniq p⟩
  subst g
  exact hne ((hstep _ hkA D₁ f hd₁ hf).unique hfr hgs)

private theorem ordered_graph (ha : ∀ i, belongs i A → ∀ j, graphAt R j i → belongs j A)
    (hex : ∀ i, belongs i A → ∃! y, entry R φ v i y) :
    ∃ f, functionOn f A ∧ orderedEntries R φ v f := by
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc
  let ψ := entryF φ b (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2))
  have hψ (i y : M) : ψ.Realize default (Fin.snoc (Fin.snoc (Fin.snoc v R) i) y) ↔
      entry R φ v i y := by
    have hb : Fin.snoc (Fin.snoc (Fin.snoc v R) i) y ∘ b = v := by
      funext k
      simp only [b,Function.comp_apply,Fin.snoc_castSucc]
    simp only [ψ,realize_entry,Fin.snoc_last,Fin.snoc_castSucc,hb]
  obtain ⟨B,f,hf,hf'⟩ := ground_function A ψ (Fin.snoc v R) (fun i hi => by
    simp only [hψ]
    exact hex i hi)
  have hfA : functionOn f A := ⟨B,hf.1⟩
  have he (i : M) (hi : belongs i A) (y : M) :
      graphAt f i y ↔ entry R φ v i y := (hf' i hi y).trans (hψ _ _)
  refine ⟨f,hfA,fun i y hiy => ?_⟩
  have hi := hfA.domain hiy
  obtain ⟨F,hF,hFy⟩ := (he i hi y).mp hiy
  obtain ⟨E,g,hE,hg,hgF,hgy⟩ := hF i y hFy
  refine ⟨E,g,hE,hg,?_,hgy⟩
  intro p hp
  obtain ⟨_,hg⟩ := hg
  obtain ⟨j,hj,z,_,hpair⟩ := hg.1 _ hp
  exact (graphAt_iff hpair f).mp ((he j (ha _ hi _ ((hE _).mp hj)) z).mpr ⟨F,hF,p,hgF _ hp,hpair⟩)

private theorem ordered_extend (hf : orderedEntries R φ v f) (hd : groundPredecessors R i D)
    (hfi : functionOn f D)
    (hs : groundStep φ v i f y) : entry R φ v i y := by
  obtain ⟨q,hq⟩ := pairCode_exists i y
  obtain ⟨S,hD⟩ := doubleton_exists q q
  obtain ⟨F,hF⟩ := ground_union₂ f S
  have sub : isSubset f F := fun p hp => (hF p).mpr (.inl hp)
  refine ⟨F,?_,q,(hF q).mpr (.inr ((hD _).mpr (.inl rfl))),hq⟩
  rintro j z ⟨p,hp,hpair⟩
  rcases (hF p).mp hp with hpf | hpd
  · obtain ⟨E,g,hE,hg,hgf,hz⟩ := hf j z ⟨p,hpf,hpair⟩
    exact ⟨E,g,hE,hg,fun r hr => sub r (hgf r hr),hz⟩
  · obtain rfl := (singleton_iff.mpr hD p).mp hpd
    obtain ⟨rfl,rfl⟩ := hq.inj hpair
    exact ⟨D,f,hd,hfi,sub,hs⟩

private theorem ordered_total (ha : groundWellOrder A R)
    (hstep : ∀ i, belongs i A → ∀ D g, groundPredecessors R i D → functionOn g D →
      ∃! y, groundStep φ v i g y) :
    ∀ i, belongs i A → ∃! y, entry R φ v i y := by
  have huniq := ordered_functional ha hstep
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc
  let ψ := entryF φ b (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2))
  obtain ⟨D,hD⟩ := ground_separate A (notQ (exQ ψ)) (Fin.snoc v R)
  have hd (i : M) : belongs i D ↔ belongs i A ∧ ¬∃ y, entry R φ v i y := by
    have hb (y : M) : Fin.snoc (Fin.snoc (Fin.snoc v R) i) y ∘ b = v := by
      funext k
      simp only [b,Function.comp_apply,Fin.snoc_castSucc]
    simp only [hD,ψ,notQ,exQ,BoundedFormula.realize_not,BoundedFormula.realize_ex,
      realize_entry,Fin.snoc_last,Fin.snoc_castSucc,hb]
  intro i hi
  suffices ∃ y, entry R φ v i y by
    obtain ⟨y,hy⟩ := this
    exact ⟨y,hy,fun z hz => huniq i hi z y hz hy⟩
  by_contra hn
  obtain ⟨j,hj,hmin⟩ := ha.minimal (D := D) (fun j hj => ((hd j).mp hj).1)
    (show ∃ j, belongs j D from ⟨i,(hd i).mpr ⟨hi,hn⟩⟩)
  obtain ⟨hjA,hbad⟩ := (hd j).mp hj
  obtain ⟨E,hE,_⟩ := ha.predecessors j
  have hex : ∀ k, belongs k E → ∃! z, entry R φ v k z := by
    intro k hk
    have hkA := (ha.1 _ _ ((hE k).mp hk)).1
    have he : ∃ z, entry R φ v k z := by
      by_contra hnone
      exact hmin k ((hE k).mp hk) ((hd k).mpr ⟨hkA,hnone⟩)
    obtain ⟨z,hz⟩ := he
    exact ⟨z,hz,fun w hw => huniq _ hkA w z hw hz⟩
  obtain ⟨f,hf,hrec⟩ := ordered_graph (R := R)
    (fun k hk l hl => (hE l).mpr (ha.2.2.1 l k j hl ((hE k).mp hk))) hex
  obtain ⟨y,hy,_⟩ := hstep j hjA E f hE hf
  exact hbad ⟨y,ordered_extend hrec hE hf hy⟩

/-- Recursion over a well-order of the ground model. No a priori
bound on the outputs is needed. All functions, both those in the step
hypothesis and the unique solution, are graphs belonging to the model. -/
theorem ground_wellOrder_recursion (A R : M) (ha : groundWellOrder A R)
    (φ : Code (n+3)) (v : Fin n → M)
    (hstep : ∀ i, belongs i A → ∀ D g, groundPredecessors R i D → functionOn g D →
      ∃! y, groundStep φ v i g y) :
    ∃! F, functionOn F A ∧ orderedEntries R φ v F := by
  obtain ⟨F,hf,he⟩ := ordered_graph (fun _ _ _ h => (ha.1 _ _ h).1)
    (ordered_total ha hstep)
  refine ⟨F,⟨hf,he⟩,?_⟩
  rintro f ⟨hf',he'⟩
  have hu := ordered_functional ha hstep
  have hF : ∀ i y, graphAt F i y → entry R φ v i y := fun _ _ h => ⟨F,he,h⟩
  have hG : ∀ i y, graphAt f i y → entry R φ v i y := fun _ _ h => ⟨f,he',h⟩
  exact extensionality fun p =>
    ⟨ordered_subgraph hf' hf hG hF hu p,ordered_subgraph hf hf' hF hG hu p⟩

end Michael.Internal
