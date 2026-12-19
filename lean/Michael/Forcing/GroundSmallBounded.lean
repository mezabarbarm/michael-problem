module

public import Michael.Forcing.GroundCoverEnumeration

/-! # Bounded small families exclude a cofinal rank at the first cardinal -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundSmallBounded (B w K : M) : Prop :=
  ∀ A, isSubset A B → embeds A K → ∃ g, belongs g B ∧
    ∀ f, belongs f A → groundEventuallyLE f g w

def groundSmallBoundedF (B w K : Fin n) : Code n :=
  allQ (impQ (isSubsetF (Fin.last n) B.castSucc)
    (impQ (embedsF (Fin.last n) K.castSucc)
      (exQ (belongsF (Fin.last (n+1)) B.castSucc.castSucc ⊓ allQ
        (impQ (belongsF (Fin.last (n+2)) (Fin.last n).castSucc.castSucc)
          (groundEventuallyLEF (Fin.last (n+2)) (Fin.last (n+1)).castSucc
            w.castSucc.castSucc.castSucc))))))

theorem realize_groundSmallBounded (B w K : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundSmallBoundedF B w K).Realize e v ↔ groundSmallBounded (v B) (v w) (v K) := by
  simp only [groundSmallBoundedF,groundSmallBounded,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_isSubset,realize_embeds,
    realize_groundEventuallyLE,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {B w K R : M}

theorem groundSmallBounded.no_rank (hb : groundSmallBounded B w K) :
    ¬groundRankData R B w K := by
  rintro ⟨hr,hmono,hcofinal,_⟩
  let φ : Code 4 := belongsF 3 0 ⊓ exQ (graphAtF 1 3 4 ⊓ belongsF 2 4)
  obtain ⟨G,hG,hG'⟩ := ground_uniformize K φ ![B,R] (by
    intro α hα
    obtain ⟨z,hz,β,hzβ,hαβ⟩ := hcofinal α hα
    refine ⟨z,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt]
    exact ⟨hz,β,hzβ,hαβ⟩)
  have hg (α z : M) (hαz : graphAt G α z) : belongs z B ∧
      ∃ β, graphAt R z β ∧ belongs α β := by
    have h := hG' α z hαz
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt] at h
    exact h
  obtain ⟨A,hA,_⟩ := hG.range
  have hAB : isSubset A B := by
    intro z hz
    obtain ⟨α,hαz⟩ := (hA z).mp hz
    exact (hg α z hαz).1
  obtain ⟨f,hf,hbound⟩ := hb A hAB (hG.onto hA).reverse
  obtain ⟨α,hα,hfα,_⟩ := hr.2 f hf
  obtain ⟨z,hαz,_⟩ := hG.entry hα
  obtain ⟨hz,β,hzβ,hαβ⟩ := hg α z hαz
  have hsub := hmono z hz f hf (hbound z ((hA z).mpr ⟨α,hαz⟩)) β α hzβ hfα
  exact ground_not_self α (hsub α hαβ)

end Michael.Internal
