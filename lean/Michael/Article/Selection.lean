module

public import Michael.Second.Covers

/-! # The lower-cover selection statement of Lemma 2.2 -/

@[expose] public section
set_option autoImplicit false
open Set Filter Topology

namespace Michael.Article

/-- The color sets only need to be finite. The cover supplies a color
at every coordinate, so a separate nonemptiness hypothesis is redundant. -/
theorem lemma_2_2 {E : Type*} {Y : ℕ → Type*} [∀ i, Finite (Y i)]
    [∀ i, TopologicalSpace (Y i)] [∀ i, DiscreteTopology (Y i)]
    (O : E → Set B) (ho : ∀ e, IsOpen (O e)) (hl : ∀ e, IsLowerSet (O e))
    (hc : ∀ x, ∃ e, x ∈ O e) (c : E → ∀ i, Y i)
    (w : B) (hw : ∀ i, 0 < w i) (ht : Tendsto w atTop atTop) :
    ∃ S : Set E, (∀ x, ∃ e ∈ S, x ∈ O e) ∧
      ∀ i, ((fun e => c e i) '' S).ncard ≤ w i := by
  obtain ⟨v, _, h⟩ := Second.covers O ho hl hc c
  obtain ⟨S, hS, hsize⟩ := h w hw ht
  exact ⟨S, hS, fun i => (ncard_le_ncard (subset_insert _ _)).trans (hsize i)⟩

end Michael.Article
