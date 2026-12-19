module

public import Michael.Model.GroundSumLocalChartSteps
public import Michael.Forcing.GroundGenericChartHulls

/-!
# Master conditions and tagged advances in the actual quotient

The new hull can satisfy an arbitrary additional internal closure
operation on a sufficiently large carrier. The initial cut need not
be the base. There is no assumption of a master-advance property in
the generic extension.
-/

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
variable {J₀ A₀ D₁ E₀ S₀ L₀ : hg.Extension ho.preorder}

set_option maxHeartbeats 1000000 in
theorem groundSumIteration.chart_master [Countable M]
    (h : groundSumIteration w D₀ κ C V X₀ Y₀ m) (hs : groundIndexSystem w W D₀ κ I C)
    (hγl : groundLayer V C w γ P R) (hγ : ordinalSet γ) (hδ : ordinalSet δ)
    (hγδ : isSubset γ δ) (hδκ : isSubset δ κ)
    (hl : groundLayer V C w δ S L) (k : GroundFactor hg ho σ S L S₀ L₀)
    (ch : GroundTailCharts (hg.embed ho w) (hg.embed ho γ) (hg.embed ho δ) S₀ L₀ J₀ A₀ D₁ E₀)
    (book : groundTailOrderBook hg ho V C w γ J₀ A₀ D₁) :
    groundChartMaster (hg.embed ho w) S₀ J₀ A₀ D₁ := by
  let _ := hg.zfc ho
  have hκ := hs.second.cardinal.1
  obtain ⟨D,H,A,ha⟩ := ground_history_parameters hs.alphabet hκ w
  have hγκ : isSubset γ κ := fun _ e => hδκ _ (hγδ _ e)
  have hγD := (ha.cut_iff hκ hγ).mpr hγκ
  have hδD := (ha.cut_iff hκ hδ).mpr hδκ
  have hproper := h.prefix_proper hs hγ hγκ hγl
  have hcl := (h.local_systems hs ha).and hs.omega (h.layer_tests hs hγl ha)
  obtain ⟨Y,hY⟩ := hg.match_chart_hulls ho hs.omega hproper (ha.parameters hγD hγl.1 R)
    ha.point (ha.stage hγD hγl.1) ha.sets ha.relations (ha.cut _ hγD)
    (k.labels_in (ha.stage hδD hl.1)) hcl
  refine ⟨Y,?_⟩
  intro X pred hX hx hpred e Q Z _ heQ heZ r q hr hq
  obtain ⟨i,_,hei,_⟩ := ch.cuts.2 _ (ch.carriers.domain heQ)
  obtain ⟨i,T,K,π,rfl,hi,hπ,f⟩ := book e i Q Z hei heQ heZ
  have hiδ := (hg.embed_mem ho i δ).mp (ch.cuts.value (ch.carriers.domain heQ) hei)
  have hio := hδ.member hiδ
  have hiκ := hδκ _ hiδ
  have hγi := (hg.embed_subset ho γ i).mp (ch.base _ _ hei)
  have hiD := (ha.cuts i).mpr (.inl hiκ)
  have hth := ha.stage hiD hi.1
  have hqh := f.labels_in hth
  obtain ⟨E,U,_,_,⟨hm,ht⟩,_,huw,hu,hwu,hru,hqu,hγe,hie,hQu,hull,hint,hmast⟩ :=
    hY X pred hX hx hpred i Q r q (ha.cut _ hiD) hqh hr hq
  obtain ⟨p,hmp,hpq⟩ := hm.factor_initial hγl hi hγ hio hγi (hκ.1 _ hiκ) hγe hie hπ f
    (hull T Q Z hth hqh hQu) (ht i hiD hie hγi T K π hi hπ) hmast hq hqu
  exact ⟨U,p,hu,hwu,huw,hru,hmp,hpq,h.chart_advances hs hγl hγ hδ hδκ ch book ha hm ht hull hint⟩

end Michael.Internal
