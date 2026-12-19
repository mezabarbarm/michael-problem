module

public import Michael.Model.GroundTailFactorThreadMix
public import Michael.Model.GroundTailFactorFusion

/-!
# Realizing an internal reading relation by one active condition

Given a thread with internally countable range, a predense projection
and a prescribed active prefix, the old mixture has exactly this prefix.
On a dense set below that prefix the choice made by the thread and the
mixture are equivalent tests for membership in a cone. The dense set
may be different from the original domain of the thread.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]

variable {C T w κ δ i S L P R τ a p s q r : M}

/-- The restriction of the left condition is the only prefix consulted
by the coordinate comparisons. -/
theorem groundHistoryLE.of_tail_mix (hr : groundHistory r δ C w)
    (hq : groundHistory q δ C w) (hs : groundHistory s δ C w)
    (hT : groundRules T κ C w) (hC : functionOn C κ)
    (hκ : ordinalSet κ) (hδκ : isSubset δ κ) (hi : ordinalSet i)
    (ha : groundRestriction a r i) (hp : groundRestriction p s i)
    (hap : groundHistoryLE T i a p)
    (hmix : ∀ j x y u, ¬belongs j i → graphAt q j x → graphAt s j y →
      groundHistory u j C w → groundRestriction a u i → groundComparison T j u x y)
    (hle : groundHistoryLE T δ r q) : groundHistoryLE T δ r s := by
  intro j hj u z y hu hz hy
  by_cases hji : belongs j i
  · exact hap j hji u z y (hu.nested ha hr.1.1 (hi.1 j hji))
      ((ha.at_iff hr.1.1 hji z).mpr hz) ((hp.at_iff hs.1.1 hji y).mpr hy)
  · have hij : isSubset i j := by
      have hj' := hκ.member (hδκ j hj)
      rcases ground_ordinal_compare hi hj' with h|rfl|h
      · exact hj'.1 _ h
      · exact fun _ h => h
      · exact (hji h).elim
    obtain ⟨x,hx,_⟩ := hq.1.1.entry hj
    have hux := hle j hj u z x hu hz hx
    have hu' := hu.history hr
    have hxy := hmix j x y u hji hx hy hu' (ha.nested hu hr.1.1 hij)
    obtain ⟨Y,hY,hzY⟩ := hr.1.2 j z hz
    obtain ⟨m,hm,_⟩ := hT.1.entry (hδκ j hj)
    exact ⟨m,hm,(hT.2 _ _ hm u hu' Y hY z hzY).2.2.1 x y
      (hq.1.letter hC hY hx) (hs.1.letter hC hY hy)
      ((groundComparison.at_iff hT.1 hm).mp hux) ((groundComparison.at_iff hT.1 hm).mp hxy)⟩

/-- K is the long order, L the short order and ρ the projection.
On a dense set of tests w below the prefix, w extends q iff w extends
the long condition read on its projection. -/
def groundThreadRealization (K L ρ p V q : M) : Prop :=
  graphAt ρ q p ∧ ∀ u a, graphAt ρ u a → graphAt L a p →
    ∃ v d s, graphAt K v u ∧ graphAt ρ v d ∧ graphAt V d s ∧ (graphAt K v q ↔ graphAt K v s)

variable {b K X Y t W₀ I γ π σ B A c : M} {G : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z U J ρ H₀ V p₀ : hg.Extension ho.preorder}
variable [Countable M]

theorem groundSumIteration.realize_thread
    (h : groundSumIteration w K κ C T X Y t) (hs : groundIndexSystem w W₀ K κ I C)
    (hl : groundLayer T C w δ S L) (hi : groundLayer T C w i A B)
    (hio : ordinalSet i) (hid : isSubset i δ) (hδκ : isSubset δ κ)
    (hτ : groundHistoryProjection τ S A i)
    (hπ : groundHistoryProjection π A P γ) (hσ : groundHistoryProjection σ S P γ)
    (ki : GroundFactor hg ho π A B Q Z) (k : GroundFactor hg ho σ S L U J)
    (j : GroundTailFactor hg ho τ U J Q Z ρ)
    (hm : groundMasterSupply P R w) (hp : belongs p₀ Q)
    (hv : groundThread Q Z ρ H₀ V) (hpre : groundProjectedPredense Z ρ H₀ p₀)
    (hH₀ : isSubset H₀ U) (hsmall : embeds H₀ (hg.embed ho w)) :
    ∃ q, groundThreadRealization J Z ρ p₀ V q := by
  let _ := hg.zfc ho
  have small : isSubset H₀ (hg.embed ho S) := by
    intro s hs'
    obtain ⟨s,d,hsd,_,rfl⟩ := (k.carrier _).mp (hH₀ _ hs')
    exact (hg.embed_mem ho _ _).mpr ((show functionOn σ S from ⟨P,hσ.1⟩).domain hsd)
  obtain ⟨D,F,hD,hd,hf,hread,hdrive⟩ := ki.expose_small_thread hv small hs.omega hm hsmall
  obtain ⟨p,c,hpc,hc,rfl⟩ := (ki.carrier _).mp hp
  have hpA := (show functionOn π A from ⟨P,hπ.1⟩).domain hpc
  have hiκ : isSubset i κ := fun x hx => hδκ _ (hid _ hx)
  obtain ⟨A',B',b',hA',hB',_,ho'⟩ := h.1.order hs.alphabet hiκ hio.1
  obtain ⟨rfl,rfl⟩ := hi.unique (show groundLayer T C w i A' B' from ⟨hA',hB'⟩)
  obtain ⟨q,hq,hpq,hmix⟩ := h.mix_readings hs hi hio hid hδκ ho' hd
    (fun s e => (hl.1 _).mp (hD _ e)) hf hpA
  have hqp := (hτ.at_iff hl.1 ((hl.1 _).mpr hq) p).mpr hpq
  have hqU := k.active.mpr ⟨c,hc,hσ.compose_at hl.1 hτ hπ hqp hpc⟩
  have hqρ := (j.read _ _).mpr ⟨hqU,(hg.embed_graph ho _ _ _).mpr hqp⟩
  refine ⟨_,hqρ,?_⟩
  intro u a hua hap
  obtain ⟨d,s,hda,hds⟩ := hv.decides hpre hap
  obtain ⟨d,_,_,_,rfl⟩ := (ki.carrier _).mp (hv.entry hds).1
  obtain ⟨s,_,_,_,rfl⟩ := (k.carrier _).mp (hH₀ _ (hv.entry hds).2)
  obtain ⟨e,he,hed,hes⟩ := hdrive _ _ hds
  have hde := ki.up he hed
  have hep := ki.preorder.2.2 _ _ _ hde (ki.preorder.2.2 _ _ _ hda hap)
  have hes' := hread e s he hes
  obtain ⟨v,hvu,hve⟩ := j.projection.lift hua (ki.preorder.2.2 _ _ _ hde hda)
  obtain ⟨v,_,_,_,rfl⟩ := (k.carrier _).mp (k.preorder.2.1 _ _ hvu).1
  obtain ⟨l,hsl,hel⟩ := hv.2.1 _ _ hes'
  obtain ⟨l,_,_,_,rfl⟩ := (ki.carrier _).mp (ki.preorder.2.1 _ _ hel).2
  have hvU := (k.preorder.2.1 _ _ hvu).1
  have hv' := k.history_of_member hl hvU
  have hs' := (hl.1 _).mp (hD _ (hf.entry _ _ hes).2)
  have hev := hτ.2 _ _ ((hg.embed_graph ho _ _ _).mp ((j.read _ _).mp hve).2)
  have hls := hτ.2 _ _ ((hg.embed_graph ho _ _ _).mp ((j.read _ _).mp hsl).2)
  have hκ := hs.second.cardinal.1
  refine ⟨_,_,_,hvu,hve,hes',?_,?_⟩
  · intro hvq
    have le := groundHistoryLE.of_tail_mix hv' hq hs' h.1 hs.alphabet.1 hκ hδκ hio hev hls
      ((hi.2.at_iff _ _).mp (ki.down hel)).2.2
      (fun j y x u hj hy hx hu hu' => (hmix e s hes j x y u hj hx hy hu hu').1)
      ((hl.2.at_iff _ _).mp (k.down hvq)).2.2
    exact k.up hvU ((hl.2.at_iff _ _).mpr ⟨(hl.1 _).mpr hv',(hl.1 _).mpr hs',le⟩)
  · intro hvs
    have le := groundHistoryLE.of_tail_mix hv' hs' hq h.1 hs.alphabet.1 hκ hδκ hio hev hpq
      ((hi.2.at_iff _ _).mp (ki.down hep)).2.2
      (fun j x y u hj hx hy hu hu' => (hmix e s hes j x y u hj hx hy hu hu').2)
      ((hl.2.at_iff _ _).mp (k.down hvs)).2.2
    exact k.up hvU ((hl.2.at_iff _ _).mpr ⟨(hl.1 _).mpr hv',(hl.1 _).mpr hq,le⟩)

end Michael.Internal
