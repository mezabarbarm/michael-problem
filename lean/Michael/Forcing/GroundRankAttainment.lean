module

public import Michael.Forcing.GroundImageSup

/-! # Countable attainment of the covering rank on compact sets -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w κ V F X T B P K R δ : M}

theorem ground_rank_countable_attainment (hκ : ordinalSet κ) (hw : omegaSet w)
    (hB : baireSpace B w) (ht : topology X T) (hX : lindelof X T w)
    (hop : ∀ U, belongs U F → productOpen U P X T B w)
    (hV : functionGraph V κ F) (hr : functionGraph R B κ)
    (hR : ∀ z, belongs z B → ∀ α, graphAt R z α → groundRankEntry V κ X B w z α)
    (hk : baireCompact K B w) (hKB : isSubset K B)
    (hδ : groundImageSup R K δ) (hδκ : belongs δ κ) :
    ∃ D, isSubset D K ∧ embeds D w ∧ groundImageSup R D δ := by
  by_cases hatt : ∃ z, belongs z K ∧ graphAt R z δ
  · obtain ⟨z,hz,hzδ⟩ := hatt
    obtain ⟨D,hD⟩ := doubleton_exists z z
    have hs : singletonSet D z := fun x => (hD x).trans
      ⟨fun h => h.elim id id,fun h => .inl h⟩
    exact ⟨D,fun x hx => ((hs x).mp hx).symm ▸ hz,
      (groundFinite.singleton hw hs).countable hw,
      groundImageSup.singleton hr hs (hKB z hz) hzδ⟩
  have strict (z α : M) (hz : belongs z K) (hzα : graphAt R z α) : belongs α δ := by
    have ha := hκ.member (hr.value (hKB z hz) hzα)
    rcases (ha.subset_iff_le (hκ.member hδκ)).mp (hδ.upper hz hzα) with ha | he
    · exact ha
    · exact (hatt ⟨z,hz,he ▸ hzα⟩).elim
  have hδsub : isSubset δ κ := hκ.1 δ hδκ
  obtain ⟨S,hS,_⟩ := ground_graph_image hV hδsub
  have hSF : isSubset S F := hS.subset hV hδsub
  obtain ⟨C,hC,_⟩ := ground_down_star K B w
  obtain ⟨Q,hQ,_⟩ := ground_product X C
  have hQS : covers Q S := by
    intro p hp
    obtain ⟨x,hx,f,hf,hpair⟩ := (hQ p).mp hp
    obtain ⟨hfB,z,hz,hfz⟩ := (hC f).mp hf
    obtain ⟨α,_,hzα,_⟩ := hr.2 z (hKB z hz)
    obtain ⟨i,hi,U,hiU,hUxf⟩ := (hR z (hKB z hz) α hzα).2.1 x hx f hfB hfz
    have hiδ := (hκ.member hδκ).1 α (strict z α hz hzα) i hi
    exact ⟨U,(hS U).mpr ⟨i,hiδ,hiU⟩,(graphAt_iff hpair U).mp hUxf⟩
  obtain ⟨E,hES,hEc,hQE⟩ := hC.subcovers hk hw hB hKB ht hX hQ hQS
    (fun U hU => hop U (hSF U hU))
  obtain ⟨G,hG,hG'⟩ := ground_uniformize E (belongsF 3 0 ⊓ graphAtF 1 3 2) ![δ,V] (by
    intro U hU
    obtain ⟨i,hi,hiU⟩ := (hS U).mp (hES U hU)
    refine ⟨i,?_⟩
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    exact ⟨hi,hiU⟩)
  have hg (U i : M) (hUi : graphAt G U i) : belongs i δ ∧ graphAt V i U := by
    have h := hG' U i hUi
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_graphAt] at h
    exact h
  let φ : Code 5 := belongsF 4 0 ⊓ exQ (exQ
    (graphAtF 1 3 5 ⊓ (graphAtF 2 4 6 ⊓ belongsF 5 6)))
  obtain ⟨H,hH,hH'⟩ := ground_uniformize E φ ![K,G,R] (by
    intro U hU
    obtain ⟨i,hUi,_⟩ := hG.entry hU
    obtain ⟨z,hz,α,hzα,hiα⟩ := (hδ.mem_iff i).mp (hg U i hUi).1
    refine ⟨z,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt]
    exact ⟨hz,i,α,hUi,hzα,hiα⟩)
  have hh (U z : M) (hUz : graphAt H U z) : belongs z K ∧
      ∃ i α, graphAt G U i ∧ graphAt R z α ∧ belongs i α := by
    have h := hH' U z hUz
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt] at h
    exact h
  obtain ⟨D,hD,_⟩ := hH.range
  have hDK : isSubset D K := by
    intro z hz
    obtain ⟨U,hUz⟩ := (hD z).mp hz
    exact (hh U z hUz).1
  have hDc : embeds D w := (hH.onto hD).reverse.trans hEc
  have hDB : isSubset D B := fun z hz => hKB z (hDK z hz)
  obtain ⟨γ,hγ,_⟩ := ground_image_sup hr hDB
  have hγδ : isSubset γ δ := hγ.mono hδ hDK
  have hγord := hγ.ordinal (fun z α hz hzα => hκ.member (hr.value (hDB z hz) hzα))
  have hγκ : belongs γ κ := hγord.subset_mem (hκ.member hδκ) hκ hγδ hδκ
  have index_bound (U : M) (hUE : belongs U E) :
      ∃ i, belongs i γ ∧ graphAt V i U := by
    obtain ⟨z,hUz,_⟩ := hH.entry hUE
    obtain ⟨_,i,α,hUi,hzα,hiα⟩ := hh U z hUz
    exact ⟨i,hγ.upper ((hD z).mpr ⟨U,hUz⟩) hzα i hiα,(hg U i hUi).2⟩
  have lower (z : M) (hz : belongs z K) : groundLowerCover V γ X B w z := by
    intro x hx f hf hfz
    obtain ⟨U,hUE,hUxf⟩ := hQE.tube hQ x hx f ((hC f).mpr ⟨hf,z,hz,hfz⟩)
    obtain ⟨i,hi,hiU⟩ := index_bound U hUE
    exact ⟨i,hi,U,hiU,hUxf⟩
  have hδγ : isSubset δ γ := hδ.least (fun z α hz hzα =>
    (hR z (hKB z hz) α hzα).le_of_cover hκ hγκ (lower z hz))
  have he : γ = δ := extensionality fun x => ⟨hγδ x,hδγ x⟩
  exact ⟨D,hDK,hDc,he ▸ hγ⟩

end Michael.Internal
