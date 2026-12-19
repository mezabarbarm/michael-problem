module

public import Michael.Forcing.GroundCofinalityPreservation
public import Michael.Forcing.GroundRankCriterion
public import Michael.Forcing.GroundBitValues

/-! # The first two Hartogs cardinals in the generic extension -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.GroundGeneric

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w A B K κ f : M} {G : Set M}
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem embed_injection (hf : injectiveGraph f A B) :
    injectiveGraph (hg.embed ho f) (hg.embed ho A) (hg.embed ho B) := by
  refine ⟨hg.embed_function ho hf.1,?_⟩
  rintro x y z ⟨hx,hy⟩
  obtain ⟨a,c,hac,rfl,rfl⟩ := (hg.graph_embed_iff ho f x z).mp hx
  obtain ⟨b,d,hbd,rfl,he⟩ := (hg.graph_embed_iff ho f y _).mp hy
  obtain rfl := hg.embed_injective ho he
  exact congrArg (hg.embed ho) (hf.2 a b c ⟨hac,hbd⟩)

theorem preserves_cardinal (hc : groundCardinalPreservation P R t)
    (hκ : cardinalSet κ) : cardinalSet (hg.embed ho κ) := by
  obtain ⟨a,ha,hf⟩ := hc κ hκ
  rw [ha.unique (ho.checked κ)] at hf
  have h := (hg.truth ho.preorder (cardinalSetF (0 : Fin 1)) (fun _ => ho.check κ)).mpr
    ⟨t,hg.top_mem ho,hf⟩
  exact (realize_cardinalSet _ _ _).mp h

theorem embed_hartogs (hA : ordinalSet A) (hκ : groundHartogs A κ)
    (hc : cardinalSet (hg.embed ho κ)) :
    groundHartogs (hg.embed ho A) (hg.embed ho κ) := by
  let _ := hg.zfc ho
  refine ⟨hc,hc.no_embed ((hg.embed_mem ho A κ).mpr (hκ.above hA)),?_⟩
  intro i hi
  obtain ⟨a,ha,rfl⟩ := (hg.belongs_embed_iff ho i κ).mp hi
  exact hg.embed_embeds ho (hκ.small a ha)

theorem first_two_hartogs (hw : omegaSet w) (hK : groundHartogs w K)
    (hκ : groundHartogs K κ) (hc : groundCardinalPreservation P R t) :
    omegaSet (hg.embed ho w) ∧
    groundHartogs (hg.embed ho w) (hg.embed ho K) ∧
    groundHartogs (hg.embed ho K) (hg.embed ho κ) :=
  ⟨hg.embed_omega ho hw,hg.embed_hartogs ho hw.ordinal hK (hg.preserves_cardinal ho hc hK.cardinal),
    hg.embed_hartogs ho hK.cardinal.1 hκ (hg.preserves_cardinal ho hc hκ.cardinal)⟩

theorem rankPrinciple (hw : omegaSet w) (hK : groundHartogs w K)
    (hκ : groundHartogs K κ) (hc : groundCardinalPreservation P R t)
    {A : hg.Extension ho.preorder} (hA : baireSpace A (hg.embed ho w))
    (hsize : embeds A (hg.embed ho κ))
    (hbound : groundSmallBounded A (hg.embed ho w) (hg.embed ho K))
    (hno : ∀ R, ¬groundRankData R A (hg.embed ho w) (hg.embed ho κ)) :
    groundRankPrinciple (hg.Extension ho.preorder) := by
  obtain ⟨hw',hK',hκ'⟩ := hg.first_two_hartogs ho hw hK hκ hc
  exact ⟨hg.embed ho w,A,hg.embed ho K,hg.embed ho κ,hw',hA,hK',hκ',hsize,hbound,hno⟩

end Michael.Internal.GroundGeneric
