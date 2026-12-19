module

public import Michael.Model.GroundTailFactorList
public import Michael.Forcing.GroundTailFactorComposition

/-!
# The interval hypotheses for every pair of consecutive cuts

Laver in the iterated extension follows by recovering an old generic
over the earlier cut, then transporting the result for the original
short interval. No isomorphism of proper classes of names is used.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t T C w W K κ I S L γ δ σ X Y m : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
variable {U B J A D E : hg.Extension ho.preorder}

variable [hg.Extension ho.preorder ⊨ ZFC.theory]

theorem groundTailOrderBook.intervals
    (book : groundTailOrderBook hg ho T C w γ J A D)
    (h : GroundTailCharts (hg.embed ho w) (hg.embed ho γ) (hg.embed ho δ) U B J A D E)
    (hs : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hγl : groundLayer T C w γ P R) (hδ : ordinalSet δ)
    (hγδ : belongs γ δ) (hδκ : isSubset δ κ)
    (prev : groundAllIntervals T C w δ) :
    GroundTailIntervals (hg.embed ho w) J A D := by
  have jon : functionOn J (hg.embed ho w) := ⟨_,h.cuts⟩
  have bound (n a) (hi : graphAt J n (hg.embed ho a)) : belongs a δ :=
    (hg.embed_mem ho _ _).mp (h.cuts.value (jon.domain hi) hi)
  constructor
  · intro n Q Z hQ hZ
    obtain ⟨i,hi,_⟩ := jon.entry (h.carriers.domain hQ)
    obtain ⟨a,S',L',π,rfl,ha,hπ,f⟩ := book n i Q Z hi hQ hZ
    have had := bound _ _ hi
    have hak : isSubset a κ := fun x hx => hδκ _ (hδ.1 _ had _ hx)
    have hga := (hg.embed_subset ho _ _).mp (h.base n _ hi)
    obtain ⟨T',U',c,hT',hU',_,hc⟩ := ht.order hs.alphabet hak (hδ.member had).1
    obtain ⟨rfl,rfl⟩ := ha.unique ⟨hT',hU'⟩
    refine ⟨_,f.forcing hc ?_⟩
    intro p hp
    obtain ⟨x,⟨hx,hr,_,_⟩,_⟩ := ((hγl.1 _).mp hp).extend hs.omega hs.alphabet hak hga
    exact ⟨x,(hπ.at_iff ha.1 ((ha.1 x).mpr hx) p).mpr hr⟩
  · intro n Q Z hQ hZ
    obtain ⟨i,hi,_⟩ := jon.entry (h.carriers.domain hQ)
    obtain ⟨a,S',L',π,rfl,ha,hπ,f⟩ := book n i Q Z hi hQ hZ
    exact prev.fixed hδ hγδ hγl hg ho a (bound _ _ hi)
      ((hg.embed_subset ho _ _).mp (h.base n _ hi)) _ _ _ _ _ ha hπ f
  · intro n l i Q Z Q' Z' hnl hi hQ hZ hQ' hZ'
    obtain ⟨j,hj,_⟩ := jon.entry (h.carriers.domain hQ')
    obtain ⟨a,S',L',π,rfl,ha,hπ,f⟩ := book n i Q Z hi hQ hZ
    obtain ⟨d,T',U',σ',rfl,hd,hσ',k⟩ := book l j Q' Z' hj hQ' hZ'
    have had := (hg.embed_mem ho _ _).mp (h.strict _ _ _ _ hnl hi hj)
    have hadd := (hδ.member (bound _ _ hj)).1 a had
    have hak : isSubset a κ := fun x hx => hδκ _ (hδ.1 _ (bound _ _ hi) _ hx)
    have hdk : isSubset d κ := fun x hx => hδκ _ (hδ.1 _ (bound _ _ hj) _ hx)
    have hao := hδ.member (bound _ _ hi)
    obtain ⟨T₀,U₀,c,hT₀,hU₀,_,hc⟩ := ht.order hs.alphabet hak hao.1
    obtain ⟨rfl,rfl⟩ := ha.unique ⟨hT₀,hU₀⟩
    obtain ⟨τ,hτ,_⟩ := ground_history_projection hd.1 ha.1 hadd
    have hτp := hτ.projection hs.omega hs.alphabet ht hdk hadd hao.1 hd.1 ha.1 hd.2 ha.2
    have he : ∀ x y p, graphAt τ x y → graphAt π y p → graphAt σ' x p :=
      fun _ _ _ hxy hyp => hσ'.compose_at hd.1 hτ hπ hxy hyp
    obtain ⟨ρ,r⟩ := f.tail_history k hτp hd.1 hπ hσ' hτ
    refine ⟨ρ,r.restriction hτ,r.projection,?_⟩
    intro t' ht' V hv D' E' g
    obtain ⟨H,hH,hG,hv'⟩ := f.recover hv
    obtain ⟨D₀,E₀,g₀⟩ := hτp.factor k.order hH hc
    have hh := prev d (bound _ _ hj) a had _ _ c _ _ τ ha hd hτ hc H hH D₀ E₀ g₀
    exact r.last_laver f k hτp he hc hs.omega hH hG hv' g ⟨D₀,E₀,g₀,hh⟩

end Michael.Internal
