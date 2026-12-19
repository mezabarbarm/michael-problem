module

public import Michael.Forcing.GroundCoverFilter

/-! # Finite choices made by an internal ultrafilter -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundComplement (D Ω V : M) : Prop :=
  ∀ x, belongs x D ↔ belongs x Ω ∧ ¬belongs x V

def groundComplementF (D Ω V : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (belongsF (Fin.last n) Ω.castSucc ⊓ notQ (belongsF (Fin.last n) V.castSucc)))

theorem realize_groundComplement (D Ω V : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundComplementF D Ω V).Realize e v ↔ groundComplement (v D) (v Ω) (v V) := by
  simp only [groundComplementF,groundComplement,allQ,iffQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

def groundFiber (D Ω f a : M) : Prop :=
  ∀ x, belongs x D ↔ belongs x Ω ∧ graphAt f x a

def groundFiberF (D Ω f a : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (belongsF (Fin.last n) Ω.castSucc ⊓ graphAtF f.castSucc (Fin.last n) a.castSucc))

theorem realize_groundFiber (D Ω f a : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFiberF D Ω f a).Realize e v ↔ groundFiber (v D) (v Ω) (v f) (v a) := by
  simp only [groundFiberF,groundFiber,allQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w Ω U A f : M}

theorem ground_complement (Ω V : M) : ∃! D, groundComplement D Ω V := by
  obtain ⟨D,hD⟩ := ground_separate Ω (notQ (belongsF 1 0)) ![V]
  have hd : groundComplement D Ω V := by
    intro x
    simp only [hD,notQ,BoundedFormula.realize_not,realize_belongs]
    rfl
  exact ⟨D,hd,fun E he => extensionality fun x => (he x).trans (hd x).symm⟩

theorem ground_fiber (Ω f a : M) : ∃! D, groundFiber D Ω f a := by
  obtain ⟨D,hD⟩ := ground_separate Ω (graphAtF 0 2 1) ![f,a]
  have hd : groundFiber D Ω f a := by
    intro x
    simp only [hD,realize_graphAt]
    rfl
  exact ⟨D,hd,fun E he => extensionality fun x => (he x).trans (hd x).symm⟩

omit [M ⊨ ZFC.theory] in
theorem ultrafilterOn.nonempty (h : ultrafilterOn Ω U) {D : M} (hd : belongs D U) :
    ∃ x, belongs x D := by
  by_contra hn
  exact h.proper D (fun x hx => hn ⟨x,hx⟩) hd

theorem ultrafilterOn.finite_intersection (h : ultrafilterOn Ω U) (hw : omegaSet w)
    (ha : groundFinite A w) (hAU : isSubset A U) :
    ∃ D, belongs D U ∧ groundIntersection D Ω A :=
  ground_finite_intersection hw h.univ
    (fun X hX Y hY => h.intersection X Y hX hY) ha hAU

theorem ultrafilterOn.finite_cover (h : ultrafilterOn Ω U) (hw : omegaSet w)
    (ha : groundFinite A w) (hs : ∀ V, belongs V A → isSubset V Ω)
    (hc : covers Ω A) : ∃ V, belongs V A ∧ belongs V U := by
  by_contra hn
  let φ : Code 4 := groundComplementF 3 0 2 ⊓ belongsF 3 1
  obtain ⟨G,hG,hG'⟩ := ground_uniformize A φ ![Ω,U] (by
    intro V hV
    obtain ⟨D,hD,hV'|hD'⟩ := h.decide V (hs V hV)
    · exact (hn ⟨V,hV,hV'⟩).elim
    · refine ⟨D,?_⟩
      simp only [φ,BoundedFormula.realize_inf,realize_groundComplement,realize_belongs]
      exact ⟨hD,hD'⟩)
  have hg (V D : M) (hVD : graphAt G V D) : groundComplement D Ω V ∧ belongs D U := by
    have he := hG' V D hVD
    simp only [φ,BoundedFormula.realize_inf,realize_groundComplement,realize_belongs] at he
    exact he
  obtain ⟨L,hL,_⟩ := hG.range
  have hLf : groundFinite L w := ha.image (hG.onto hL)
  have hLU : isSubset L U := by
    intro D hD
    obtain ⟨V,hVD⟩ := (hL D).mp hD
    exact (hg V D hVD).2
  obtain ⟨W,hWU,hW⟩ := h.finite_intersection hw hLf hLU
  obtain ⟨x,hx⟩ := h.nonempty hWU
  obtain ⟨hxΩ,hall⟩ := (hW x).mp hx
  obtain ⟨V,hVA,hxV⟩ := hc x hxΩ
  obtain ⟨D,hVD,_⟩ := hG.entry hVA
  exact (((hg V D hVD).1 x).mp (hall D ((hL D).mpr ⟨V,hVD⟩))).2 hxV

theorem ultrafilterOn.finite_fiber (h : ultrafilterOn Ω U) (hw : omegaSet w)
    (ha : groundFinite A w) (hf : functionGraph f Ω A) :
    ∃ a, belongs a A ∧ ∃ D, belongs D U ∧ groundFiber D Ω f a := by
  obtain ⟨L,G,hG,hG'⟩ := ground_function A (groundFiberF 3 0 1 2) ![Ω,f] (by
    intro a _
    simp only [realize_groundFiber]
    exact ground_fiber Ω f a)
  have hg (a D : M) (haA : belongs a A) (haD : graphAt G a D) : groundFiber D Ω f a :=
    (realize_groundFiber _ _ _ _ _ _).mp ((hG' a haA D).mp haD)
  have hL : groundFinite L w := ha.image hG
  have hs (D : M) (hD : belongs D L) : isSubset D Ω := by
    obtain ⟨a,haA,haD⟩ := hG.2 D hD
    exact fun x hx => ((hg a D haA haD x).mp hx).1
  have hc : covers Ω L := by
    intro x hx
    obtain ⟨a,haA,hxa,_⟩ := hf.2 x hx
    obtain ⟨D,hDL,haD,_⟩ := hG.1.2 a haA
    exact ⟨D,hDL,(hg a D haA haD x).mpr ⟨hx,hxa⟩⟩
  obtain ⟨D,hDL,hDU⟩ := h.finite_cover hw hL hs hc
  obtain ⟨a,haA,haD⟩ := hG.2 D hDL
  exact ⟨a,haA,D,hDU,hg a D haA haD⟩

end Michael.Internal
