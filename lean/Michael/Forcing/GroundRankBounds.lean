module

public import Michael.Forcing.GroundRankThreshold

/-! # Existence and compact bounds of the internally coded covering rank -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w μ κ V F X T B P K : M}

theorem ground_lower_cover_bound (hκ : groundHartogs μ κ) (hμ : groundIndexSize μ)
    (hwm : embeds w μ) (hV : surjectiveGraph V κ F) (hw : omegaSet w)
    (hB : baireSpace B w) (ht : topology X T) (hX : lindelof X T w)
    (hP : cartesian P X B) (hcover : covers P F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w)
    (hk : baireCompact K B w) (hKB : isSubset K B) :
    ∃ α, belongs α κ ∧ ∀ z, belongs z K → groundLowerCover V α X B w z := by
  obtain ⟨D,hD,_⟩ := ground_down_star K B w
  obtain ⟨Q,hQ,_⟩ := ground_product X D
  have hc : covers Q F := by
    intro p hp
    obtain ⟨x,hx,f,hf,hpair⟩ := (hQ p).mp hp
    exact hcover p ((hP p).mpr ⟨x,hx,f,((hD f).mp hf).1,hpair⟩)
  obtain ⟨E,hEF,hEc,hQE⟩ := hD.subcovers hk hw hB hKB ht hX hQ hc hop
  obtain ⟨α,hα,hbound⟩ := groundIndexedTube.of_countable hκ hμ hwm hV hEF hEc (hQE.tube hQ)
  exact ⟨α,hα,fun z hz x hx f hf hfz => hbound x hx f ((hD f).mpr ⟨hf,z,hz,hfz⟩)⟩

theorem ground_cover_rank_exists (hκ : groundHartogs μ κ) (hμ : groundIndexSize μ)
    (hwm : embeds w μ) (hV : surjectiveGraph V κ F) (hw : omegaSet w)
    (hB : baireSpace B w) (ht : topology X T) (hX : lindelof X T w)
    (hP : cartesian P X B) (hcover : covers P F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w) :
    ∃ R, functionGraph R B κ ∧ ∀ z, belongs z B → ∀ α,
      graphAt R z α ↔ groundRankEntry V κ X B w z α := by
  apply ground_rank_threshold hκ.cardinal.1
  intro z hz
  obtain ⟨K,hK⟩ := doubleton_exists z z
  have hs : singletonSet K z := fun x => (hK x).trans
    ⟨fun h => h.elim id id,fun h => .inl h⟩
  have hKB : isSubset K B := fun x hx => ((hs x).mp hx).symm ▸ hz
  have hk : baireCompact K B w := (groundFinite.singleton hw hs).compact
  obtain ⟨α,hα,hbound⟩ := ground_lower_cover_bound hκ hμ hwm hV hw hB ht hX hP hcover hop hk hKB
  exact ⟨α,hα,hbound z ((hs z).mpr rfl)⟩

theorem ground_cover_rank_compact_bound (hκ : groundHartogs μ κ) (hμ : groundIndexSize μ)
    (hwm : embeds w μ) (hV : surjectiveGraph V κ F) (hw : omegaSet w)
    (hB : baireSpace B w) (ht : topology X T) (hX : lindelof X T w)
    (hP : cartesian P X B) (hcover : covers P F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w)
    {R : M} (hR : ∀ z, belongs z B → ∀ β, graphAt R z β → groundRankEntry V κ X B w z β)
    (hk : baireCompact K B w) (hKB : isSubset K B) :
    ∃ α, belongs α κ ∧ ∀ z β, belongs z K → graphAt R z β → isSubset β α := by
  obtain ⟨α,hα,hbound⟩ := ground_lower_cover_bound hκ hμ hwm hV hw hB ht hX hP hcover hop hk hKB
  exact ⟨α,hα,fun z β hz hzβ => (hR z (hKB z hz) β hzβ).le_of_cover
    hκ.cardinal.1 hα (hbound z hz)⟩

theorem ground_cover_rank_cofinal (hκ : ordinalSet κ) (hw : omegaSet w)
    (hB : baireSpace B w) {R : M} (hr : functionGraph R B κ)
    (hR : ∀ z, belongs z B → ∀ β, graphAt R z β → groundRankEntry V κ X B w z β)
    (hn : ∀ α, belongs α κ → ¬groundIndexedTube V α X B) :
    ∀ α, belongs α κ → ∃ z, belongs z B ∧ ∃ β, graphAt R z β ∧ belongs α β := by
  intro α hα
  by_contra hnot
  apply hn α hα
  intro x hx f hf
  obtain ⟨β,hβ,hfβ,_⟩ := hr.2 f hf
  have hsub : isSubset β α := by
    apply ((hκ.member hβ).subset_iff_le (hκ.member hα)).mpr
    rcases ground_ordinal_compare (hκ.member hβ) (hκ.member hα) with he | he | he
    · exact .inl he
    · exact .inr he
    · exact (hnot ⟨f,hf,β,hfβ,he⟩).elim
  exact ((hR f hf β hfβ).2.1.mono hsub) x hx f hf
    (groundEventuallyLE.refl hw ((hB f).mp hf))

end Michael.Internal
