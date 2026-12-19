module

public import Michael.Model.GroundSumLocalFactorTests
public import Michael.Model.GroundTailChartAdvances

/-! # The actual local extension property at every scheduled pair of cuts -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π T K σ τ w E A D p q s r a d F J x y : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z B Y ρ U X : hg.Extension ho.preorder}
variable {C V κ X₀ Y₀ m I D₀ W γ i j δ : M}
variable {H : M} {J₀ A₀ D₁ E₀ S₀ L₀ : hg.Extension ho.preorder}

theorem GroundFactor.labels_in
    (f : GroundFactor hg ho π S L Q Z) (hsv : isSubset S H) :
    isSubset Q (hg.embed ho H) := by
  intro x hx
  obtain ⟨x,_,hx',_,rfl⟩ := (f.carrier _).mp hx
  exact (hg.embed_mem ho _ _).mpr (hsv _ ((show functionOn π S from ⟨P,f.projection.graph⟩).domain hx'))

theorem GroundTailFactor.at_restriction
    (f : GroundFactor hg ho σ T K B Y) (hj : groundLayer V C w j T K)
    (hτ : groundHistoryProjection τ T S i)
    {ρ' : hg.Extension ho.preorder}
    (h : GroundTailFactor hg ho τ B Y Q Z ρ')
    (hr : groundHistoryProjection ρ B Q (hg.embed ho i)) :
    GroundTailFactor hg ho τ B Y Q Z ρ := by
  let _ := hg.zfc ho
  have h' := h.restriction hτ
  have he : ρ' = ρ := by
    apply (show functionOn ρ' B from ⟨_,h'.1⟩).ext ⟨_,hr.1⟩
    intro u hu v
    constructor
    · intro hv
      obtain ⟨y,_,hy,_⟩ := hr.1.2 u hu
      exact (hr.2 _ _ hy).unique (f.active_functions hj u hu) (h'.2 _ _ hv) ▸ hy
    · intro hv
      obtain ⟨y,_,hy,_⟩ := h'.1.2 u hu
      exact (h'.2 _ _ hy).unique (f.active_functions hj u hu) (hr.2 _ _ hv) ▸ hy
  exact he ▸ h

set_option maxHeartbeats 1000000 in
theorem groundSumIteration.chart_advances [Countable M]
    (h : groundSumIteration w D₀ κ C V X₀ Y₀ m) (hs : groundIndexSystem w W D₀ κ I C)
    (hγl : groundLayer V C w γ P R) (hγ : ordinalSet γ) (hδ : ordinalSet δ)
    (hδκ : isSubset δ κ)
    (ch : GroundTailCharts (hg.embed ho w) (hg.embed ho γ) (hg.embed ho δ) S₀ L₀ J₀ A₀ D₁ E₀)
    (book : groundTailOrderBook hg ho V C w γ J₀ A₀ D₁)
    (ha : groundHistoryParameters κ C w D H A)
    (hm : groundLocalMasterSystem V C w κ D₀ E)
    (ht : ∀ i, belongs i D → belongs i E → groundLayerFactorTests V C w γ P R i E)
    (hull : ∀ S Q Z, isSubset S H → isSubset Q (hg.embed ho H) → belongs Q U →
      groundFactorHull hg ho S E Q Z U)
    (hint : intersectionSet (hg.embed ho E) U (hg.embed ho A)) :
    groundChartAdvances (hg.embed ho w) J₀ A₀ D₁ U := by
  let _ := hg.zfc ho
  intro n l i j Q Z B Y ρ _ hnl hni hlj hnQ hnZ hlB hlY hiu hju hqu hbu hr _
  obtain ⟨i,S,L,π,rfl,hi,hπ,f⟩ := book n i Q Z hni hnQ hnZ
  obtain ⟨j,T,K,σ,rfl,hj,hσ,k⟩ := book l j B Y hlj hlB hlY
  have hij := (hg.embed_mem ho i j).mp (ch.strict _ _ _ _ hnl hni hlj)
  have hjδ := (hg.embed_mem ho j δ).mp (ch.cuts.value (ch.carriers.domain hlB) hlj)
  have hjκ := hδκ j hjδ
  have hiκ := hm.ordinal.1 _ hjκ i hij
  have hjo := hm.ordinal.member hjκ
  have hio := hjo.member hij
  have hγi := (hg.embed_subset ho γ i).mp (ch.base _ _ hni)
  have hγj := (hg.embed_subset ho γ j).mp (ch.base _ _ hlj)
  have hid := (ha.cuts i).mpr (.inl hiκ)
  have hjd := (ha.cuts j).mpr (.inl hjκ)
  have hie := (hg.embed_mem ho i E).mp ((hint _).mpr ⟨hiu,(hg.embed_mem ho _ _).mpr (ha.cut _ hid)⟩)
  have hje := (hg.embed_mem ho j E).mp ((hint _).mpr ⟨hju,(hg.embed_mem ho _ _).mpr (ha.cut _ hjd)⟩)
  have hsh := ha.stage hid hi.1
  have hth := ha.stage hjd hj.1
  have hu := hull S Q Z hsh (f.labels_in hsh) hqu
  have hu' := hull T B Y hth (k.labels_in hth) hbu
  have hsub := hjo.1 i hij
  have hstep := hm.tagged_all hjo (hm.ordinal.1 _ hjκ) hje i hio hsub hie S L hi T K hj
  obtain ⟨τ,hτ,_⟩ := ground_history_projection hj.1 hi.1 hsub
  have hτp := hm.restrict hio (hm.ordinal.1 _ hjκ) hsub hi hj hτ
  obtain ⟨ρ',hρ'⟩ := f.tail_history k hτp hj.1 hπ hσ hτ
  have hρ := hρ'.at_restriction k hj hτ hr
  apply hu.advance hu' f k hρ (ht j hjd hje hγj T K σ hj hσ) (hstep τ hτ)
  · intro p hp a ha'
    exact h.localize_prefix hs hγl hi hγ hγi (hm.ordinal.1 _ hiκ) hπ f hp ha'
  · intro p q s hp hsq hb
    exact hρ.restore f k hi hj hτ hπ hσ hs.omega hio hsub hp hsq hb

end Michael.Internal
