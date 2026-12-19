module

public import Michael.Forcing.GroundRelativeLaverPredensityFactor
public import Michael.Model.GroundTailFactorPrefixes

/-! # Exact prefix restoration for active histories

The first change strengthens only the part in G. To restore the
middle prefix after advancement, paste it back. Lift any comparison
on the new prefix to the original prefix and compare the common tail.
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

theorem groundSumIteration.localize_prefix
    (h : groundSumIteration w D₀ κ C V X₀ Y₀ m) (hs : groundIndexSystem w W D₀ κ I C)
    (hγl : groundLayer V C w γ P R) (hi : groundLayer V C w i S L)
    (hγ : ordinalSet γ) (hγi : isSubset γ i) (hiκ : isSubset i κ)
    (hπ : groundHistoryProjection π S P γ) (f : GroundFactor hg ho π S L Q Z)
    (hp : belongs (hg.embed ho p) Q) (ha : a ∈ G) :
    ∃ q d, d ∈ G ∧ graphAt π q d ∧ graphAt R d a ∧ graphAt L q p ∧
      ∀ u, graphAt Z u (hg.embed ho p) → groundCompatible Z u (hg.embed ho q) := by
  obtain ⟨b,hb,hpb⟩ := f.active.mp hp
  have hpS := (show functionOn π S from ⟨P,hπ.1⟩).domain hpb
  have hp' := (hi.1 _).mp hpS
  obtain ⟨d,hd,hda,hdb⟩ := hg.directed ha hb
  obtain ⟨q,⟨hq,hist,hdq⟩,_⟩ := hp'.replace ((hγl.1 _).mp (hg.domain hd)) hs.omega hγi
  have hqS := (hi.1 _).mpr hist
  have hqd := (hπ.at_iff hi.1 hqS _).mpr hdq
  have hqQ := f.active.mpr ⟨d,hd,hqd⟩
  have hqp := (hi.2.at_iff _ _).mpr ⟨hqS,hpS,h.1.lift hiκ hγi hγ.1 hp' (hπ.2 _ _ hpb)
    hq hist ((hγl.2.at_iff _ _).mp hdb).2.2⟩
  refine ⟨q,d,hd,hqd,hda,hqp,?_⟩
  apply f.below_of_tail hγl hi hπ hγ hs.second.cardinal.1 hiκ h.1 hs.alphabet.1 hqQ hd
  intro z _ j x y t hj hx hy ht _
  obtain rfl := hp'.1.1.single ((hq.outside (hist.1.1.domain hx) hj x).mp hx) hy
  obtain ⟨U,hU,hxU⟩ := hist.1.2 _ _ hx
  obtain ⟨c,hc,_⟩ := h.1.1.entry (hiκ _ (hist.1.1.domain hx))
  exact ⟨c,hc,(h.1.2 _ _ hc t ht U hU x hxU).1⟩

theorem GroundTailFactor.restore
    (j' : GroundTailFactor hg ho τ B Y Q Z ρ)
    (f : GroundFactor hg ho π S L Q Z) (k : GroundFactor hg ho σ T K B Y)
    (hi : groundLayer V C w i S L) (hj : groundLayer V C w j T K)
    (hτ : groundHistoryProjection τ T S i)
    (hπ : groundHistoryProjection π S P γ) (hσ : groundHistoryProjection σ T P γ)
    (hw : omegaSet w) (hio : ordinalSet i) (hij : isSubset i j)
    (hp : belongs (hg.embed ho p) Q) (hsq : graphAt τ s q)
    (hbelow : ∀ u, graphAt Z u (hg.embed ho p) → groundCompatible Z u (hg.embed ho q)) :
    ∃ t, graphAt ρ t (hg.embed ho p) ∧ ∀ u, graphAt Y u t → groundCompatible Y u (hg.embed ho s) := by
  obtain ⟨b,hb,hpb⟩ := f.active.mp hp
  have hpS := (show functionOn π S from ⟨P,hπ.1⟩).domain hpb
  have hsT := (show functionOn τ T from ⟨S,hτ.1⟩).domain hsq
  have hs := (hj.1 _).mp hsT
  obtain ⟨t,⟨ht,hist,hpt⟩,_⟩ := hs.replace ((hi.1 _).mp hpS) hw hij
  have htp := (hτ.at_iff hj.1 ((hj.1 _).mpr hist) p).mpr hpt
  have htB := k.active.mpr ⟨b,hb,hσ.compose_at hj.1 hτ hπ htp hpb⟩
  have htp' := (j'.read _ _).mpr ⟨htB,(hg.embed_graph ho _ _ _).mpr htp⟩
  refine ⟨_,htp',?_⟩
  intro u hut
  obtain ⟨a,_,hua,_⟩ := j'.projection.graph.2 _ (k.preorder.2.1 _ _ hut).1
  obtain ⟨d,hda,hdq⟩ := hbelow _ (j'.projection.mono hua htp' hut)
  obtain ⟨z,hzu,hzd⟩ := j'.projection.lift hua hda
  have hzB := (k.preorder.2.1 _ _ hzu).1
  obtain ⟨z,_,_,_,rfl⟩ := (k.carrier _).mp hzB
  obtain ⟨d,_,_,_,rfl⟩ := (f.carrier _).mp (f.preorder.2.1 _ _ hdq).1
  have hzd' := hτ.2 _ _ ((hg.embed_graph ho _ _ _).mp ((j'.read _ _).mp hzd).2)
  have hsq' := hτ.2 _ _ hsq
  have hdq' := ((hi.2.at_iff _ _).mp (f.down hdq)).2.2
  obtain ⟨hzT,_,hzt⟩ := (hj.2.at_iff _ _).mp (k.down (k.preorder.2.2 _ _ _ hzu hut))
  have hz := (hj.1 z).mp hzT
  refine ⟨_,hzu,k.up hzB ((hj.2.at_iff _ _).mpr ⟨hzT,hsT,?_⟩)⟩
  intro l hl a x y ha hx hy
  by_cases hli : belongs l i
  · exact hdq' l hli a x y (ha.nested hzd' hz.1.1 (hio.1 l hli))
      ((hzd'.at_iff hz.1.1 hli x).mpr hx) ((hsq'.at_iff hs.1.1 hli y).mpr hy)
  · exact hzt l hl a x y ha hx ((ht.outside hl hli y).mpr hy)

end Michael.Internal
