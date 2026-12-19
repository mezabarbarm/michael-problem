module

public import Michael.Ultra.GroundSlowRows
public import Michael.First.GroundInsertionOldPackets
public import Michael.Model.GroundSumTag

/-!
# Slow compact images in a further Laver extension

The base of the tail forcing is the intermediate model, not the initial
model. "Old" singles out its reals coming from the initial prefix.
The uniform row estimate is an explicit hypothesis, with the same
quantifier order as (rowuniform). Arbitrary branch words are allowed in
the last extension; the proof pulls back one letter at a time, not a
whole infinite word. All widths are calculated on the internal omega.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M]
variable {w B E L U C D a q : M}

structure groundSlowFrame (w B E L U C : M) : Prop where
  alphabet : groundLabelAlphabet w B E
  row : ∀ i, belongs i w → ∃ l m r A, graphAt L i l ∧ graphAt U i m ∧
    graphAt C i r ∧ graphAt E i A ∧ belongs l w ∧ isSubset i l ∧ groundUltraRow w m A

/-- The selected word F is not required to be in the intermediate model. -/
def groundSlowImage (w B E L U C y : M) : Prop :=
  ∃ F v, groundLabelWord w B E F ∧ functionGraph v w w ∧ functionGraph y w w ∧
    groundSlowPeak v y ∧ ∀ i l m r t, graphAt L i l → graphAt U i m →
      graphAt C i r → graphAt F i t → groundSlowBlock l m r t v

def groundSlowTail (w L U C D a q : M) : Prop :=
  ∃ K, belongs K w ∧ ∀ i, belongs i w → ¬belongs i K →
    ∀ l m r V t, graphAt L i l → graphAt U i m → graphAt C i r →
      graphAt D i V → belongs t V → groundSlowTest l m r t a q

def groundSlowUniform (w E L U C : M) (Old : M → Prop) : Prop :=
  ∀ D, functionOn D w →
    (∀ i V A, graphAt D i V → graphAt E i A → isSubset V A) →
    (∀ i V j, graphAt D i V → isSuccessor i j → embeds V j) →
    ∃ a, Old a ∧ groundMonPlus w a ∧ ∀ q, Old q → groundBairePlus w q →
      groundSlowTail w L U C D a q

variable [M ⊨ ZFC.theory]

theorem omegaSet.slow_width (hw : omegaSet w) :
    ∃ d, groundWidth w d ∧ ∀ i j, belongs i w → isSuccessor i j → graphAt d i j := by
  obtain ⟨d,hd,h⟩ := ground_definable_function w w (isSuccessorF 0 1) (default : Fin 0 → M)
    isSuccessor (fun _ _ => realize_isSuccessor _ _ _ _) (by
      intro i hi
      obtain ⟨j,_,hj⟩ := hw.1.2 i hi
      exact ⟨j,hj,fun _ he => he.unique hj⟩) (by
      intro i hi j hj
      obtain ⟨k,hk,hk'⟩ := hw.1.2 i hi
      exact (hk'.unique hj) ▸ hk)
  refine ⟨d,⟨hd,?_,?_⟩,fun i j hi hji => (h i hi j).mpr hji⟩
  · intro i j hij he
    have hi := (show functionOn d w from ⟨_,hd⟩).domain hij
    exact he i (((h i hi j).mp hij i).mpr (.inr rfl))
  · intro n hn
    refine ⟨n,hn,?_⟩
    intro i j hij hni x hx
    have hi := (show functionOn d w from ⟨_,hd⟩).domain hij
    apply ((h i hi j).mp hij x).mpr
    rcases ground_ordinal_compare (hw.member_ordinal hn) (hw.member_ordinal hi) with e|rfl|e
    · exact .inl ((hw.member_ordinal hi).1 n e x hx)
    · exact .inl hx
    · exact (hni e).elim

namespace GroundGeneric
variable {P R b l m r t : M} {G : Set M} (hg : GroundGeneric P R G) (ho : forcingOrder P R b)

theorem embed_slow_test (h : groundSlowTest l m r t a q) :
    groundSlowTest (hg.embed ho l) (hg.embed ho m) (hg.embed ho r)
      (hg.embed ho t) (hg.embed ho a) (hg.embed ho q) := by
  obtain ⟨n,j,hln,hnm,hnj,hjm,hW⟩ := h
  refine ⟨_,_,(hg.embed_subset ho l n).mpr hln,(hg.embed_mem ho n m).mpr hnm,
    (hg.embed_graph ho q n j).mpr hnj,(hg.embed_mem ho j m).mpr hjm,?_⟩
  intro k z c hnk hkj htk hak
  obtain ⟨k,z,htk',rfl,rfl⟩ := (hg.graph_embed_iff ho t k z).mp htk
  obtain ⟨k',c,hak',e,rfl⟩ := (hg.graph_embed_iff ho a _ c).mp hak
  obtain rfl := hg.embed_injective ho e
  have hw := hW k z c ((hg.embed_subset ho n k).mp hnk) ((hg.embed_subset ho k j).mp hkj)
    htk' hak'
  exact ⟨(hg.embed_subset ho z c).mpr hw.1,(hg.embed_subset ho r c).mpr hw.2⟩

theorem embed_slow_mono (h : groundUltraMono t) : groundUltraMono (hg.embed ho t) := by
  intro i j x y hij hx hy
  obtain ⟨i,x,hx',rfl,rfl⟩ := (hg.graph_embed_iff ho t i x).mp hx
  obtain ⟨j,y,hy',rfl,rfl⟩ := (hg.graph_embed_iff ho t j y).mp hy
  exact (hg.embed_subset ho x y).mpr (h i j x y ((hg.embed_mem ho i j).mp hij) hx' hy')

set_option maxHeartbeats 850000 in
/-- Given row-uniformity before the tail, every image point afterwards
has a single old witness a working simultaneously for all old q. -/
theorem slow_gap_after_laver [Countable M] (hw : omegaSet w)
    (hframe : groundSlowFrame w B E L U C) {Old : M → Prop}
    (hunif : groundSlowUniform w E L U C Old) (hlav : groundLaver P R w)
    {y : hg.Extension ho.preorder}
    (hy : groundSlowImage (hg.embed ho w) (hg.embed ho B) (hg.embed ho E)
      (hg.embed ho L) (hg.embed ho U) (hg.embed ho C) y) :
    groundUltraMono y ∧ ∃ a, Old a ∧ groundMonPlus (hg.embed ho w) (hg.embed ho a) ∧
      ∀ q, Old q → groundBairePlus w q →
        groundGap (hg.embed ho w) y (hg.embed ho a) (hg.embed ho q) := by
  let _ := hg.zfc ho
  obtain ⟨F,v,hF,hv,hy,hpeak,hblock⟩ := hy
  obtain ⟨d,hd,hstep⟩ := hw.slow_width
  obtain ⟨D,hD,hsub,hcov⟩ := hg.old_word_slalom ho hlav hd hframe.alphabet hF
  obtain ⟨a,ha,ha',hq⟩ := hunif D hD.1 hsub
    (fun i V j hi hij => hD.2 i V hi j (hstep i j (hD.1.domain hi) hij))
  refine ⟨hpeak.mono (hg.embed_omega ho hw) hy,a,ha,hg.embed_monPlus ho ha',?_⟩
  intro q hold hplus N hN
  obtain ⟨K,hK,hT⟩ := hq q hold hplus
  obtain ⟨N,hN0,rfl⟩ := (hg.belongs_embed_iff ho N w).mp hN
  obtain ⟨i,hi,hNi,hKi⟩ := hw.bound_step hN0 hK
  have hiK : ¬belongs i K := fun h => ground_not_self i ((hw.member_ordinal hi).1 K hKi i h)
  obtain ⟨l,m,r,A,hil,him,hir,hiA,hl,hil',hrow⟩ := hframe.row i hi
  obtain ⟨V,hV,_⟩ := hD.1.entry hi
  obtain ⟨t,_,hit,_⟩ := hF.1.2 _ ((hg.embed_mem ho i w).mpr hi)
  obtain ⟨t,ht,rfl⟩ := (hg.belongs_embed_iff ho t A).mp
    (hF.2 _ _ _ hit ((hg.embed_graph ho E i A).mpr hiA))
  have htest := hT i hi hiK l m r V t hil him hir hV (hcov i t hit V hV)
  obtain ⟨htf,htm⟩ := hrow.2.2.2.2 t ht
  exact (hg.embed_slow_test ho htest).window (hg.embed_omega ho hw)
    ((hg.embed_mem ho l w).mpr hl) ((hg.embed_mem ho m w).mpr hrow.1)
    (hg.embed_function ho htf) (hg.embed_slow_mono ho htm) hv hy hpeak
    (hblock _ _ _ _ _ ((hg.embed_graph ho L i l).mpr hil)
      ((hg.embed_graph ho U i m).mpr him) ((hg.embed_graph ho C i r).mpr hir) hit)
    ((hg.embed_subset ho N l).mpr (fun x hx => hil' x (hNi x hx)))

end GroundGeneric
end Michael.Internal
