module

public import Michael.Forcing.GroundImageCardinality

/-! # Product subcovers bounded by the number of reals -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundVerticalCover (X E z : M) : Prop :=
  ∀ x, belongs x X → ∃ U, belongs U E ∧ graphAt U x z

def groundVerticalCoverF (X E z : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) X.castSucc)
    (exQ (belongsF (Fin.last (n+1)) E.castSucc.castSucc ⊓
      graphAtF (Fin.last (n+1)) (Fin.last n).castSucc z.castSucc.castSucc)))

theorem realize_groundVerticalCover (X E z : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundVerticalCoverF X E z).Realize e v ↔ groundVerticalCover (v X) (v E) (v z) := by
  simp only [groundVerticalCoverF,groundVerticalCover,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w κ X T B P F z : M}

theorem ground_vertical_subcover (hw : omegaSet w) (ht : topology X T)
    (hX : lindelof X T w) (hP : cartesian P X B) (hc : covers P F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w) (hz : belongs z B) :
    ∃ E, isSubset E F ∧ embeds E w ∧ groundVerticalCover X E z := by
  obtain ⟨K,hK⟩ := doubleton_exists z z
  have hs : singletonSet K z := fun x => (hK x).trans
    ⟨fun h => h.elim id id,fun h => .inl h⟩
  have hKB : isSubset K B := fun x hx => ((hs x).mp hx).symm ▸ hz
  obtain ⟨Q,hQ,_⟩ := ground_product X K
  have hcQ : covers Q F := by
    intro p hp
    obtain ⟨x,hx,f,hf,hpair⟩ := (hQ p).mp hp
    exact hc p ((hP p).mpr ⟨x,hx,f,hKB f hf,hpair⟩)
  obtain ⟨E,hEF,hEc,hQE⟩ := ground_lindelof_compact_subcovers hw ht hX
    (groundFinite.singleton hw hs).compact hKB hQ hcQ hop
  exact ⟨E,hEF,hEc,fun x hx => hQE.tube hQ x hx z ((hs z).mpr rfl)⟩

theorem ground_small_product_cover (hw : omegaSet w) (hκ : groundIndexSize κ)
    (hBκ : embeds B κ) (hwκ : embeds w κ) (ht : topology X T)
    (hX : lindelof X T w) (hP : cartesian P X B) (hc : covers P F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w) :
    ∃ D, isSubset D F ∧ embeds D κ ∧ covers P D := by
  let φ : Code 5 := isSubsetF 4 0 ⊓ (embedsF 4 1 ⊓ groundVerticalCoverF 2 4 3)
  obtain ⟨G,hG,hG'⟩ := ground_uniformize B φ ![F,w,X] (by
    intro z hz
    obtain ⟨E,hEF,hEc,hcover⟩ := ground_vertical_subcover hw ht hX hP hc hop hz
    refine ⟨E,?_⟩
    simp only [φ,BoundedFormula.realize_inf,realize_isSubset,realize_embeds,realize_groundVerticalCover]
    exact ⟨hEF,hEc,hcover⟩)
  have hg (z E : M) (hzE : graphAt G z E) :
      isSubset E F ∧ embeds E w ∧ groundVerticalCover X E z := by
    have h := hG' z E hzE
    simp only [φ,BoundedFormula.realize_inf,realize_isSubset,realize_embeds,realize_groundVerticalCover] at h
    exact h
  obtain ⟨L,hL,_⟩ := hG.range
  obtain ⟨D,hD⟩ := ground_union L
  have hDκ : embeds D κ := hκ.union hBκ hG
    (fun z _ E hzE => (hg z E hzE).2.1.trans hwκ) (by
      intro U hU
      obtain ⟨E,hEL,hUE⟩ := (hD U).mp hU
      obtain ⟨z,hzE⟩ := (hL E).mp hEL
      exact ⟨z,hG.domain hzE,E,hzE,hUE⟩)
  refine ⟨D,?_,hDκ,?_⟩
  · intro U hU
    obtain ⟨E,hEL,hUE⟩ := (hD U).mp hU
    obtain ⟨z,hzE⟩ := (hL E).mp hEL
    exact (hg z E hzE).1 U hUE
  · intro p hp
    obtain ⟨x,hx,z,hz,hpair⟩ := (hP p).mp hp
    obtain ⟨E,hzE,_⟩ := hG.entry hz
    obtain ⟨U,hUE,hUxz⟩ := (hg z E hzE).2.2 x hx
    exact ⟨U,(hD U).mpr ⟨E,(hL E).mpr ⟨z,hzE⟩,hUE⟩,
      (graphAt_iff hpair U).mp hUxz⟩

theorem ground_bad_cover_nonempty (hw : omegaSet w)
    (hbad : ∀ E, isSubset E F → embeds E w → ¬covers P E) : ∃ p, belongs p P := by
  by_contra hn
  obtain ⟨e,_,he⟩ := hw.1.1
  exact hbad e (fun x hx => (he x hx).elim) ((groundFinite.empty hw he).countable hw)
    (fun p hp => (hn ⟨p,hp⟩).elim)

end Michael.Internal
