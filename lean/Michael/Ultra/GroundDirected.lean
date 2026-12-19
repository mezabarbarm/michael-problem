module

public import Michael.Ultra.GroundSelector

/-! # Internal induction on finite sets and directed unions -/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {n : ℕ}
variable {w A F : M}

theorem ground_finite_induction (hw : omegaSet w) (φ : Code (n+1)) (v : Fin n → M)
    (P : M → Prop) (hφ : ∀ A, φ.Realize default (Fin.snoc v A) ↔ P A)
    (he : ∀ A, isEmptySet A → P A)
    (hs : ∀ D, groundFinite D w → P D → ∀ x A, (∀ y, belongs y A ↔ belongs y D ∨ y = x) → P A)
    (hA : groundFinite A w) : P A := by
  let j := fun k : Fin n => k.castSucc.castSucc
  let ψ : Code (n+1) := allQ (impQ (embedsF (Fin.last (n+1)) (Fin.last n).castSucc)
    (groundReindex φ (Fin.snoc j (Fin.last (n+1)))))
  have hψ (i : M) : ψ.Realize default (Fin.snoc v i) ↔ ∀ B, embeds B i → P B := by
    simp only [ψ,j,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      realize_embeds,realize_groundReindex,Fin.comp_snoc,Fin.snoc_last,Fin.snoc_castSucc]
    simp only [Function.comp_def,Fin.snoc_castSucc,hφ]
  have h := ground_omega_induction hw ψ v
  simp only [hψ] at h
  obtain ⟨i,hi,hiA⟩ := hA
  apply h _ _ i hi A hiA
  · intro i hi B hb
    obtain ⟨f,hf,_⟩ := hb
    apply he
    intro x hx
    obtain ⟨j,hj,_⟩ := hf.2 x hx
    exact hi j hj
  · intro i hi ih j hij B hb
    obtain ⟨f,hf,hfi⟩ := hb
    have hF : functionOn f B := ⟨j,hf⟩
    by_cases hlast : ∃ x, graphAt f x i
    · obtain ⟨x,hx⟩ := hlast
      obtain ⟨D,hd⟩ := ground_separate B (notQ (sameF 1 0)) ![x]
      have hD (y : M) : belongs y D ↔ belongs y B ∧ y ≠ x := by
        simp only [hd,notQ,BoundedFormula.realize_not,realize_same]
        rfl
      have hDi : embeds D i := by
        refine ground_injection D i (graphAtF 0 1 2) ![f] (graphAt f)
          (fun _ _ => realize_graphAt _ _ _ _ _)
          (fun y hy => hF.entry ((hD y).mp hy).1) ?_
          (fun _ _ _ _ _ h1 h2 => hfi _ _ _ ⟨h1,h2⟩)
        intro y hy k hk
        rcases (hij k).mp (hf.value ((hD y).mp hy).1 hk) with hk'|rfl
        · exact hk'
        · exact (((hD y).mp hy).2 (hfi _ _ _ ⟨hk,hx⟩)).elim
      apply hs D ⟨i,hi,hDi⟩ (ih D hDi) x B
      intro y
      rw [hD y]
      by_cases heq : y = x
      · subst y
        simp [hF.domain hx]
      · simp [heq]
    · exact ih B ⟨f,hf.restrict_range (fun x k hk =>
        ((hij k).mp (hf.value (hF.domain hk) hk)).resolve_right
          (fun h => hlast ⟨x,h ▸ hk⟩)),hfi⟩

theorem groundFinite.directed (ha : groundFinite A w) (hw : omegaSet w)
    (hne : ∃ D, belongs D F)
    (hd : ∀ D, belongs D F → ∀ E, belongs E F → ∃ G, belongs G F ∧ isSubset D G ∧ isSubset E G)
    (hc : ∀ x, belongs x A → ∃ D, belongs D F ∧ belongs x D) :
    ∃ D, belongs D F ∧ isSubset A D := by
  let P := fun B => isSubset B A → ∃ D, belongs D F ∧ isSubset B D
  refine ground_finite_induction hw
    (impQ (isSubsetF 2 0) (exQ (belongsF 3 1 ⊓ isSubsetF 2 3))) ![A,F] P ?_ ?_ ?_ ha (fun _ => id)
  · intro B
    simp only [P,impQ,exQ,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
      BoundedFormula.realize_inf,realize_belongs,realize_isSubset]
    rfl
  · intro B he _
    obtain ⟨D,hD⟩ := hne
    exact ⟨D,hD,fun y hy => (he y hy).elim⟩
  · intro B _ ih x C hC hca
    obtain ⟨D,hD,hbd⟩ := ih (fun y hy => hca y ((hC y).mpr (.inl hy)))
    obtain ⟨E,hE,hxe⟩ := hc x (hca x ((hC x).mpr (.inr rfl)))
    obtain ⟨G,hG,hdg,heg⟩ := hd D hD E hE
    refine ⟨G,hG,fun y hy => ?_⟩
    rcases (hC y).mp hy with h|rfl
    · exact hdg y (hbd y h)
    · exact heg _ hxe

end Michael.Internal
