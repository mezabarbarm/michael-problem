module

public import Michael.Forcing.GroundImageCardinality
public import Michael.Forcing.GroundClosure

/-! # Compact rank bounds below cuts of uncountable cofinality -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {R B w κ δ K α : M}

theorem groundCountableBounds.above (h : groundCountableBounds w δ)
    (hw : omegaSet w) (hα : belongs α δ) : ∃ β, belongs β δ ∧ belongs α β := by
  obtain ⟨S,hS⟩ := doubleton_exists α α
  have hs : singletonSet S α := fun x => (hS x).trans
    ⟨fun e => e.elim id id,fun e => .inl e⟩
  obtain ⟨β,hβ,hSβ⟩ := h S (fun x hx => ((hs x).mp hx).symm ▸ hα)
    ((groundFinite.singleton hw hs).countable hw)
  exact ⟨β,hβ,hSβ α ((hs α).mpr rfl)⟩

theorem groundRankCompact.below_cut (hc : groundRankCompact R B w κ)
    (hr : functionGraph R B κ) (hκ : ordinalSet κ) (hδ : ordinalSet δ)
    (hcof : groundCountableBounds w δ) (hKB : isSubset K B)
    (hK : baireCompact K B w)
    (hbelow : ∀ z α, belongs z K → graphAt R z α → belongs α δ) :
    ∃ α, belongs α δ ∧ groundImageSup R K α := by
  obtain ⟨α,_,hKα,D,hDK,hDw,hDα⟩ := hc K hKB hK
  obtain ⟨S,hS,_⟩ := ground_graph_image hr (fun x hx => hKB x (hDK x hx))
  have hSδ : isSubset S δ := by
    intro α hα
    obtain ⟨z,hz,hzα⟩ := (hS α).mp hα
    exact hbelow z α (hDK z hz) hzα
  obtain ⟨β,hβ,hSβ⟩ := hcof S hSδ
    ((hS.embeds hr (fun x hx => hKB x (hDK x hx))).trans hDw)
  have hαβ : isSubset α β := hDα.least (by
    intro z γ hz hzγ
    exact (hδ.member hβ).1 γ (hSβ γ ((hS γ).mpr ⟨z,hz,hzγ⟩)))
  have hαo := hKα.ordinal (fun z γ hz hzγ => hκ.member (hr.value (hKB z hz) hzγ))
  exact ⟨α,hαo.subset_mem (hδ.member hβ) hδ hαβ hβ,hKα⟩

theorem groundRankData.no_cofinal_compact (hr : groundRankData R B w κ)
    (hw : omegaSet w) (hκ : ordinalSet κ) (hδ : ordinalSet δ)
    (hcof : groundCountableBounds w δ) (hKB : isSubset K B)
    (hK : baireCompact K B w)
    (hbelow : ∀ z α, belongs z K → graphAt R z α → belongs α δ)
    (hhigh : ∀ β, belongs β δ → ∃ z, belongs z K ∧
      ∃ α, graphAt R z α ∧ isSubset β α) : False := by
  obtain ⟨α,hα,hKα⟩ := hr.2.2.2.below_cut hr.1 hκ hδ hcof hKB hK hbelow
  obtain ⟨β,hβ,hαβ⟩ := hcof.above hw hα
  obtain ⟨z,hz,γ,hzγ,hβγ⟩ := hhigh β hβ
  exact ground_not_self α (hKα.upper hz hzγ α (hβγ α hαβ))

end Michael.Internal
