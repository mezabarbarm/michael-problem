module

public import Michael.Forcing.GroundCollapse
public import Michael.Forcing.GroundNatural

/-!
# The first two uncountable initial ordinals in any model of ZFC

Well-order the internal power set of A. Cantor's diagonal argument
ensures that its order type does not inject into A. Separation and
Foundation therefore give the least ordinal not injecting into A.
Choice supplies internal sections of surjections, so this definition
also implies the surjection-based predicate used for preservation.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {A B P f i w K κ μ : M}

/-- Least ordinal admitting no injection into A, using only internal witnesses. -/
structure groundHartogs (A κ : M) : Prop where
  cardinal : cardinalSet κ
  large : ¬embeds κ A
  small : ∀ i, belongs i κ → embeds i A

def groundHartogsF (A κ : Fin n) : Code n :=
  cardinalSetF κ ⊓ (notQ (embedsF κ A) ⊓
    allQ (impQ (belongsF (Fin.last n) κ.castSucc) (embedsF (Fin.last n) A.castSucc)))

theorem realize_groundHartogs (A κ : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundHartogsF A κ).Realize a v ↔ groundHartogs (v A) (v κ) := by
  simp only [groundHartogsF, allQ, impQ, notQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_inf, realize_cardinalSet, realize_embeds,
    realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.cardinal,h.large,h.small⟩⟩

variable [M ⊨ ZFC.theory]

/-- Choose the first member of each fibre in a well-order of the domain. -/
theorem surjectiveGraph.reverse (h : surjectiveGraph f A B) : embeds B A := by
  obtain ⟨R,hR⟩ := ground_wellOrder A
  let r := fun y x => graphAt f x y ∧ ¬ ∃ j, graphAt R j x ∧ graphAt f j y
  have dom {x y : M} (e : graphAt f x y) : belongs x A :=
    functionOn.domain (f := f) (A := A) ⟨B,h.1⟩ e
  refine ground_injection B A (graphAtF 0 3 2 ⊓
    notQ (exQ (graphAtF 1 4 3 ⊓ graphAtF 0 4 2))) ![f,R] r ?_ ?_
    (fun _ _ _ e => dom e.1) (fun _ _ _ _ _ e e' => h.1.single (dom e.1) e.1 e'.1)
  · intro y x
    simp only [notQ,exQ,BoundedFormula.realize_not,BoundedFormula.realize_ex,
      BoundedFormula.realize_inf,realize_graphAt]
    rfl
  · intro y hy
    obtain ⟨D,hD⟩ := ground_separate A (graphAtF 0 2 1) ![f,y]
    have hd (x : M) : belongs x D ↔ belongs x A ∧ graphAt f x y := by
      simp only [hD,realize_graphAt]
      rfl
    obtain ⟨u,hu,he⟩ := h.2 y hy
    obtain ⟨x,hx,hm⟩ := hR.2.2.2 D (fun x hx => ((hd x).mp hx).1)
      ⟨u,(hd u).mpr ⟨hu,he⟩⟩
    have hxy := ((hd x).mp hx).2
    refine ⟨x,⟨hxy,?_⟩,?_⟩
    · rintro ⟨j,hjx,hjy⟩
      have hne : j ≠ x := by
        rintro rfl
        exact hR.2.1 _ hjx
      have hxj := hm j ((hd _).mpr ⟨dom hjy,hjy⟩) hne
      exact hR.2.1 _ (hR.2.2.1 _ _ _ hjx hxj)
    · intro j hj
      by_contra hne
      exact hj.2 ⟨x,hm j ((hd _).mpr ⟨dom hj.1,hj.1⟩) hne,hxy⟩

/-- The diagonal set is formed in the model, even when the powerset
has only countably many members from an external viewpoint. -/
theorem ground_cantor (hP : powerSet P A) : ¬embeds P A := by
  rintro ⟨f,hf,hi⟩
  obtain ⟨D,hD⟩ := ground_separate A (exQ (graphAtF 0 2 1 ⊓ notQ (belongsF 1 2))) ![f]
  have hd (x : M) : belongs x D ↔ belongs x A ∧ ∃ S, graphAt f S x ∧ ¬belongs x S := by
    simp only [hD,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,realize_graphAt,realize_belongs]
    rfl
  obtain ⟨x,hx,he,_⟩ := hf.2 D ((hP _).mpr (fun x hx => ((hd x).mp hx).1))
  have hn : ¬belongs x D := by
    intro h
    obtain ⟨S,hs,hns⟩ := ((hd x).mp h).2
    exact hns (hi _ _ _ ⟨he,hs⟩ ▸ h)
  exact hn ((hd _).mpr ⟨hx,D,he,hn⟩)

theorem groundHartogs.unique (h : groundHartogs A κ) (h' : groundHartogs A μ) :
    κ = μ := by
  rcases ground_ordinal_compare h.cardinal.1 h'.cardinal.1 with e | e | e
  · exact (h.large (h'.small _ e)).elim
  · exact e
  · exact (h'.large (h.small _ e)).elim

/-- The minimum ordinal which cannot be mapped injectively into A.
The proof uses the available well-ordering theorem of the ground model. -/
theorem ground_hartogs (A : M) : ∃! κ, groundHartogs A κ := by
  obtain ⟨P,hP⟩ := ground_powerset A
  obtain ⟨Y,f,hY,_,hi⟩ := ground_ordinal_bijection P
  have hlarge : ¬embeds Y A := fun h => ground_cantor hP ((show embeds P Y from ⟨f,hi⟩).trans h)
  obtain ⟨S,hS⟩ := ground_successor Y
  obtain ⟨D,hD⟩ := ground_separate S (notQ (embedsF 1 0)) ![A]
  have hd (x : M) : belongs x D ↔ belongs x S ∧ ¬embeds x A := by
    simp only [hD,notQ,BoundedFormula.realize_not,realize_embeds]
    rfl
  obtain ⟨κ,hκ,hmin⟩ := ground_minimal (show ∃ x, belongs x D from
    ⟨Y,(hd Y).mpr ⟨(hS Y).mpr (.inr rfl),hlarge⟩⟩)
  obtain ⟨hκS,hn⟩ := (hd κ).mp hκ
  have hs := hS.ordinal hY
  have hsmall (i : M) (hi : belongs i κ) : embeds i A := by
    by_contra h
    exact hmin i hi ((hd _).mpr ⟨hs.1 _ hκS _ hi,h⟩)
  have hcard : cardinalSet κ := by
    refine ⟨hs.member hκS,fun i hi f e => ?_⟩
    exact hn (e.reverse.trans (hsmall i hi))
  have h : groundHartogs A κ := ⟨hcard,hn,hsmall⟩
  exact ⟨κ,h,fun _ h' => h'.unique h⟩

theorem groundHartogs.mem_iff (h : groundHartogs A κ) (hi : ordinalSet i) :
    belongs i κ ↔ embeds i A := by
  refine ⟨h.small i,fun e => ?_⟩
  rcases ground_ordinal_compare hi h.cardinal.1 with he | rfl | he
  · exact he
  · exact (h.large e).elim
  · exact (h.large (e.of_subset (hi.1 _ he))).elim

theorem groundHartogs.above (h : groundHartogs A κ) (ha : ordinalSet A) :
    belongs A κ := (h.mem_iff ha).mpr (embeds.refl A)

/-- The internal ω₁ and ω₂, with initiality in the same sense as the
cardinal preservation formula of the forcing problem. -/
theorem ground_omega_cardinals (w : M) (hw : omegaSet w) :
    ∃ K κ, groundHartogs w K ∧ groundHartogs K κ ∧ belongs w K ∧ belongs K κ := by
  obtain ⟨K,hK,_⟩ := ground_hartogs w
  obtain ⟨κ,hκ,_⟩ := ground_hartogs K
  exact ⟨K,κ,hK,hκ,hK.above hw.ordinal,hκ.above hK.cardinal.1⟩

/-- Internal comparison of arbitrary sets via their ordinal presentations. -/
theorem ground_size_compare (A B : M) : embeds A B ∨ embeds B A := by
  obtain ⟨X,f,hX,hf,hfi⟩ := ground_ordinal_bijection A
  obtain ⟨Y,g,hY,hg,hgi⟩ := ground_ordinal_bijection B
  have a : embeds A X := ⟨f,hfi⟩
  have b : embeds B Y := ⟨g,hgi⟩
  rcases ground_ordinal_compare hX hY with h | rfl | h
  · exact .inl ((a.weaken (hY.1 _ h)).trans hg.reverse)
  · exact .inl (a.trans hg.reverse)
  · exact .inr ((b.weaken (hX.1 _ h)).trans hf.reverse)

theorem groundHartogs.dichotomy (h : groundHartogs A κ) (B : M) :
    embeds B A ∨ embeds κ B := by
  obtain ⟨X,f,hX,hf,hfi⟩ := ground_ordinal_bijection B
  rcases ground_ordinal_compare hX h.cardinal.1 with he | rfl | he
  · exact .inl ((show embeds B X from ⟨f,hfi⟩).trans (h.small X he))
  · exact .inr hf.reverse
  · exact .inr (hf.reverse.of_subset (hX.1 _ he))

/-- The internal CH dichotomy identifies the size of the power set of
ω with the first uncountable initial ordinal, in both directions. -/
theorem ground_ch_cardinals (hch : continuumHypothesis M) :
    ∃ w P K κ : M, omegaSet w ∧ powerSet P w ∧ groundHartogs w K ∧
      groundHartogs K κ ∧ embeds K P ∧ embeds P K := by
  obtain ⟨w,P,hw,hP,hch⟩ := hch
  obtain ⟨K,κ,hK,hκ,_,_⟩ := ground_omega_cardinals w hw
  have hk := (hK.dichotomy P).resolve_left (ground_cantor hP)
  refine ⟨w,P,K,κ,hw,hP,hK,hκ,hk,?_⟩
  obtain ⟨f,hf,hi⟩ := hk
  have h : functionOn f K := ⟨P,hf⟩
  obtain ⟨Y,hY,_⟩ := h.range
  have ho := h.onto hY
  have sub : isSubset Y P := by
    intro y hy
    obtain ⟨x,hx,he⟩ := ho.2 y hy
    exact hf.value hx he
  rcases hch Y sub with hc | hc
  · exact (hK.large ((show embeds K Y from ⟨f,ho.1,hi⟩).trans hc)).elim
  · exact hc.trans ho.reverse

end Michael.Internal
