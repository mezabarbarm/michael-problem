module

public import Michael.Model.GroundDelay

/-!
# The two compact rank contradictions in one model

The hypotheses separate the conclusions required from reflection and from
the two iterands. No existence of these reflected data is asserted here.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {R B w κ δ E K : M}

theorem groundRankData.compact_high (hr : groundRankData R B w κ)
    (hEB : isSubset E B) (hKB : isSubset K B)
    (hhigh : ∀ i, belongs i δ → ∃ x, belongs x E ∧ ∃ α, graphAt R x α ∧ isSubset i α)
    (hdom : ∀ x, belongs x E → ∃ y, belongs y K ∧ groundEventuallyLE x y w) :
    ∀ i, belongs i δ → ∃ y, belongs y K ∧ ∃ β, graphAt R y β ∧ isSubset i β := by
  intro i hi
  obtain ⟨x,hx,α,hxα,hiα⟩ := hhigh i hi
  obtain ⟨y,hy,hxy⟩ := hdom x hx
  obtain ⟨β,_,hyβ,_⟩ := hr.1.2 y (hKB y hy)
  have hαβ := hr.2.1 x (hEB x hx) y (hKB y hy) hxy α β hxα hyβ
  exact ⟨y,hy,β,hyβ,fun z hz => hαβ z (hiα z hz)⟩

theorem groundRankData.first_conflict (hr : groundRankData R B w κ)
    (hw : omegaSet w) (hκ : ordinalSet κ) (hδ : ordinalSet δ)
    (hcof : groundCountableBounds w δ) (hEB : isSubset E B)
    (hKB : isSubset K B) (hK : baireCompact K B w)
    (hlow : ∀ x α, belongs x E → graphAt R x α → belongs α δ)
    (hslow : ∀ y, belongs y K → ∃ f, belongs f E ∧ groundEventuallyLE y f w)
    (hhigh : ∀ i, belongs i δ → ∃ x, belongs x E ∧ ∃ y, belongs y K ∧
      groundEventuallyLE x y w ∧ ∃ α, graphAt R x α ∧ isSubset i α) : False := by
  apply hr.no_cofinal_compact hw hκ hδ hcof hKB hK
  · intro y α hy hyα
    obtain ⟨f,hf,hyf⟩ := hslow y hy
    obtain ⟨β,hβ,hfβ,_⟩ := hr.1.2 f (hEB f hf)
    have hαβ := hr.2.1 y (hKB y hy) f (hEB f hf) hyf α β hyα hfβ
    exact (hκ.member (hr.1.value (hKB y hy) hyα)).subset_mem
      (hκ.member hβ) hδ hαβ (hlow f β hf hfβ)
  · intro i hi
    obtain ⟨x,hx,y,hy,hxy,α,hxα,hiα⟩ := hhigh i hi
    obtain ⟨β,_,hyβ,_⟩ := hr.1.2 y (hKB y hy)
    have hαβ := hr.2.1 x (hEB x hx) y (hKB y hy) hxy α β hxα hyβ
    exact ⟨y,hy,β,hyβ,fun z hz => hαβ z (hiα z hz)⟩

theorem groundRankData.second_conflict (hr : groundRankData R B w κ)
    (hw : omegaSet w) (hκ : ordinalSet κ) (hδ : ordinalSet δ)
    (hcof : groundCountableBounds w δ) (hEB : isSubset E B)
    (hKB : isSubset K B) (hK : baireCompact K B w)
    (hmono : ∀ y, belongs y K → groundUltraMono y)
    (hdelay : ∀ a, belongs a E → groundMonPlus w a →
      ∃ i, belongs i δ ∧ ∃ q, belongs q E ∧ groundBairePlus w q ∧
        groundRankWindow R B w a q i)
    (hslow : ∀ y, belongs y K → ∃ a, belongs a E ∧ groundMonPlus w a ∧
      ∀ q, belongs q E → groundBairePlus w q → groundGap w y a q)
    (hhigh : ∀ i, belongs i δ → ∃ x, belongs x E ∧ ∃ α, graphAt R x α ∧ isSubset i α)
    (hdom : ∀ x, belongs x E → ∃ y, belongs y K ∧ groundEventuallyLE x y w) : False := by
  apply hr.no_cofinal_compact hw hκ hδ hcof hKB hK
  · intro y α hy hyα
    obtain ⟨a,ha,ham,hgap⟩ := hslow y hy
    obtain ⟨i,hi,q,hq,hqplus,hwin⟩ := hdelay a ha ham
    exact hδ.1 i hi α (hwin y (hKB y hy) (hmono y hy) (hgap q hq hqplus) α hyα)
  · exact hr.compact_high hEB hKB hhigh hdom

end Michael.Internal
