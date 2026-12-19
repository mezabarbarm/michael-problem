module
public import Michael.Article.SizeIteration
public import Mathlib.Order.Zorn

/-! # Localizing arbitrary Boolean truth values along the iteration -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3600000
open Set Cardinal Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open Michael.First (DigitName)
open scoped Classical
noncomputable section
namespace Michael.Article.IterationFacts
variable {S : System.{0,0} Kappa}

theorem antichain_join {P : Type} [Preorder P] (b : Completion P) :
    ∃ D : Set P, D.Pairwise (fun p q => ¬ Compatible p q) ∧
      b = ⨆ p : D, value p.val := by
  let F : Set (Set P) := {D | (∀ p ∈ D, value p ≤ b) ∧
    D.Pairwise (fun p q => ¬ Compatible p q)}
  have hc : ∀ c ⊆ F, IsChain (· ⊆ ·) c → ∃ u ∈ F, ∀ s ∈ c, s ⊆ u := by
    intro c hC h
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun s hs => subset_sUnion_of_mem hs⟩
    · rintro p ⟨s,hs,hp⟩
      exact (hC hs).1 p hp
    · rintro p ⟨s,hs,hp⟩ q ⟨t,ht,hq⟩ hn
      by_cases e : s = t
      · subst t
        exact (hC hs).2 hp hq hn
      rcases h hs ht e with i|i
      · exact (hC ht).2 (i hp) hq hn
      · exact (hC hs).2 hp (i hq) hn
  obtain ⟨D,hD,hm⟩ := zorn_subset F hc
  refine ⟨D,hD.2,le_antisymm ?_ (iSup_le fun p => hD.1 _ p.property)⟩
  intro p hp
  apply value_le_iff_mem.mp
  apply le_iff_dense.mpr
  intro r hr
  have h : ∃ q ∈ D, Compatible r q := by
    by_contra! hn
    have hi : insert r D ∈ F := by
      constructor
      · rintro q (rfl|hq)
        · exact (value_mono hr).trans (value_le_iff_mem.mpr hp)
        · exact hD.1 q hq
      · rintro q (rfl|hq) t (ht|ht) hne
        · exact (hne ht.symm).elim
        · exact hn t ht
        · subst t
          rintro ⟨s,hs,hs'⟩
          exact hn q hq ⟨s,hs',hs⟩
        · exact hD.2 hq ht hne
    have hmem : r ∈ D := hm hi (subset_insert _ _) (mem_insert r D)
    exact hn _ hmem ⟨r,le_rfl,le_rfl⟩
  obtain ⟨q,hq,s,hs,hs'⟩ := h
  exact ⟨s,hs,le_iSup_of_le (⟨q,hq⟩ : D) (value_mono hs')⟩

abbrev Algebra (S : System.{0,0} Kappa) := Completion (Condition S)
abbrev At (S : System.{0,0} Kappa) (β : Kappa) := Completion (Stage S (Iio β))
abbrev emb (S : System.{0,0} Kappa) (β : Kappa) := (projection S (IsLowerSet.Iio β)).embedding

def Early (β : Kappa) (b : Algebra S) := b ∈ range (emb S β)

theorem Early.mono {α β : Kappa} {b : Algebra S} (ha : Early α b)
    (h : α ≤ β) : Early β b := by
  obtain ⟨a,rfl⟩ := ha
  exact ⟨(restriction S (IsLowerSet.Iio α) (Iio_subset_Iio h)).embedding a,
    embedding_coherent _ _ _ _⟩

theorem bounded {T : Type} (ht : #T ≤ ℵ₁) (f : T → Kappa) :
    ∃ β : Kappa, ∀ t, f t < β := by
  obtain ⟨β,hβ⟩ := small_stages_bounded ((show #(range f) ≤ #T from mk_range_le).trans ht)
  exact ⟨β,fun t => hβ _ (mem_range_self _)⟩

theorem local_value (cc : ChainCondition (Condition S) (Order.succ ℵ₁)) (b : Algebra S) :
    ∃ β : Kappa, Early β b := by
  obtain ⟨D,hD,rfl⟩ := antichain_join b
  choose f hf using fun p : D => countableBounds_kappa p.val.support p.val.small
  obtain ⟨β,hβ⟩ := bounded (Order.lt_succ_iff.mp (cc D hD)) f
  let g (p : D) : Stage S (Iio β) := ⟨p.val, fun i hi => (hf p i hi).trans (hβ p)⟩
  refine ⟨β,⨆ p : D, value (g p),?_⟩
  rw [map_iSup]
  exact iSup_congr fun p => embedding_value _ (g p)

theorem local_family (cc : ChainCondition (Condition S) (Order.succ ℵ₁))
    {T : Type} (ht : #T ≤ ℵ₁) (f : T → Algebra S) :
    ∃ β : Kappa, ∀ t, Early β (f t) := by
  choose g hg using fun t => local_value cc (f t)
  obtain ⟨β,hβ⟩ := bounded ht g
  exact ⟨β,fun t => (hg t).mono (hβ t).le⟩

end Michael.Article.IterationFacts
end
