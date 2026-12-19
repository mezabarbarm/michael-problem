module

public import Michael.Ultra.GroundSlowCompact

/-!
# One compact set for both clauses of the second component

The row layout, eventual success of the domination requests and the
uniform selector test live in the intermediate model. The theorem below
builds a compact set in an actual Laver extension of that model, not
merely the checked copy of the intermediate compact set. The predicate
Old can be instantiated with the range of the trace of earlier reals.
Producing the three stated hypotheses by the ultrafilter forcing and
identifying a quotient extension with the full model are separate steps.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w B E L U C P R b : M} {G : Set M}

def groundSlowRequests (w E : M) (Old : M → Prop) : Prop :=
  ∀ g, Old g → ∃ N, belongs N w ∧
    ∀ i A, graphAt E i A → ¬belongs i N → ∃ t, belongs t A ∧ groundUltraAbove t g

namespace GroundGeneric
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R b)

private theorem slow_on {F : M} (hf : functionOn F w) :
    functionOn (hg.embed ho F) (hg.embed ho w) := by
  obtain ⟨X,hX⟩ := hf
  exact ⟨_,hg.embed_function ho hX⟩

private theorem slow_row {m A : M} (h : groundUltraRow w m A) :
    groundUltraRow (hg.embed ho w) (hg.embed ho m) (hg.embed ho A) := by
  refine ⟨(hg.embed_mem ho m w).mpr h.1,fun e => h.2.1
    (fun x hx => e _ ((hg.embed_mem ho x m).mpr hx)),hg.embed_finite ho h.2.2.1,
    fun e => h.2.2.2.1 (fun x hx => e _ ((hg.embed_mem ho x A).mpr hx)),?_⟩
  intro t ht
  obtain ⟨t,ht0,rfl⟩ := (hg.belongs_embed_iff ho t A).mp ht
  obtain ⟨htf,htm⟩ := h.2.2.2.2 t ht0
  exact ⟨hg.embed_function ho htf,hg.embed_slow_mono ho htm⟩

set_option maxHeartbeats 600000 in
theorem embed_slow_layout (h : groundSlowLayout w B E L U C) :
    groundSlowLayout (hg.embed ho w) (hg.embed ho B) (hg.embed ho E)
      (hg.embed ho L) (hg.embed ho U) (hg.embed ho C) := by
  refine ⟨⟨⟨hg.slow_on ho h.alphabet.1,?_⟩,?_⟩,hg.slow_on ho h.left,hg.slow_on ho h.right,
    hg.slow_on ho h.prev,?_,?_,?_,?_⟩
  · intro i A hiA
    obtain ⟨i,A,hiA',rfl,rfl⟩ := (hg.graph_embed_iff ho E i A).mp hiA
    obtain ⟨hs,hf,a,ha⟩ := h.alphabet.2 i A hiA'
    exact ⟨(hg.embed_subset ho A B).mpr hs,hg.embed_finite ho hf,_,(hg.embed_mem ho a A).mpr ha⟩
  · intro i hi
    obtain ⟨i,hi0,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hi
    obtain ⟨l,m,r,A,hil,him,hir,hiA,hl,hil',hrow⟩ := h.row i hi0
    exact ⟨_,_,_,_,(hg.embed_graph ho L i l).mpr hil,(hg.embed_graph ho U i m).mpr him,
      (hg.embed_graph ho C i r).mpr hir,(hg.embed_graph ho E i A).mpr hiA,
      (hg.embed_mem ho l w).mpr hl,(hg.embed_subset ho i l).mpr hil',hg.slow_row ho hrow⟩
  · intro i l m hil him
    obtain ⟨i,l,hil',rfl,rfl⟩ := (hg.graph_embed_iff ho L i l).mp hil
    obtain ⟨i',m,him',e,rfl⟩ := (hg.graph_embed_iff ho U _ m).mp him
    obtain rfl := hg.embed_injective ho e
    exact (hg.embed_mem ho l m).mpr (h.spans i l m hil' him')
  · intro i l hil
    obtain ⟨i,l,hil',rfl,rfl⟩ := (hg.graph_embed_iff ho L i l).mp hil
    rcases h.start i l hil' with e|⟨j,hji,hjl⟩
    · exact .inl (hg.embed_empty ho e)
    · exact .inr ⟨_,(hg.embed_mem ho j i).mpr hji,(hg.embed_graph ho U j l).mpr hjl⟩
  · intro j i m l hji hjm hil
    obtain ⟨i,l,hil',rfl,rfl⟩ := (hg.graph_embed_iff ho L i l).mp hil
    obtain ⟨j,m,hjm',rfl,rfl⟩ := (hg.graph_embed_iff ho U j m).mp hjm
    exact (hg.embed_subset ho m l).mpr
      (h.ordered j i m l ((hg.embed_mem ho j i).mp hji) hjm' hil')
  · intro j i r A t k d hji hir hjA ht htk
    obtain ⟨i,r,hir',rfl,rfl⟩ := (hg.graph_embed_iff ho C i r).mp hir
    obtain ⟨j,A,hjA',rfl,rfl⟩ := (hg.graph_embed_iff ho E j A).mp hjA
    obtain ⟨t,ht',rfl⟩ := (hg.belongs_embed_iff ho t A).mp ht
    obtain ⟨k,d,htk',rfl,rfl⟩ := (hg.graph_embed_iff ho t k d).mp htk
    exact (hg.embed_subset ho d r).mpr
      (h.bound j i r A t k d ((hg.embed_mem ho j i).mp hji) hir' hjA' ht' htk')

private theorem slow_above {t g : M} (ht : groundUltraAbove t g) :
    groundUltraAbove (hg.embed ho t) (hg.embed ho g) := by
  intro k a c hka hkc
  obtain ⟨k,a,hka',rfl,rfl⟩ := (hg.graph_embed_iff ho g k a).mp hka
  obtain ⟨k',c,hkc',e,rfl⟩ := (hg.graph_embed_iff ho t _ c).mp hkc
  obtain rfl := hg.embed_injective ho e
  exact (hg.embed_subset ho a c).mpr (ht k a c hka' hkc')

set_option maxHeartbeats 650000 in
theorem slow_compact_after_laver [Countable M] (hw : omegaSet w)
    (h : groundSlowLayout w B E L U C) (hC : functionGraph C w w)
    {Old : M → Prop} (hdom : groundSlowRequests w E Old)
    (hunif : groundSlowUniform w E L U C Old) (hlav : groundLaver P R w)
    {X : hg.Extension ho.preorder} (hX : baireSpace X (hg.embed ho w)) :
    let W := hg.embed ho w
    let prev := fun x => ∃ f, Old f ∧ x = hg.embed ho f
    ∃ K, isSubset K X ∧ baireCompact K X W ∧
      (∀ y, belongs y K → groundUltraMono y) ∧
      (∀ y, belongs y K → ∃ a, prev a ∧ groundMonPlus W a ∧
        ∀ q, prev q → groundBairePlus W q → groundGap W y a q) ∧
      (∀ x, prev x → ∃ y, belongs y K ∧ groundEventuallyLE x y W) := by
  let _ := hg.zfc ho
  have hW := hg.embed_omega ho hw
  have he := hg.embed_slow_layout ho h
  obtain ⟨K,hKX,hK,hmem⟩ := he.compact hW (hg.embed_function ho hC) hX
  refine ⟨K,hKX,hK,?_,?_,?_⟩
  · intro y hy
    obtain ⟨_,_,_,_,hy',hp,_⟩ := (hmem y).mp hy
    exact hp.mono hW hy'
  · intro y hy
    obtain ⟨_,a,ha,ha',hs⟩ := hg.slow_gap_after_laver ho hw (show groundSlowFrame w B E L U C from ⟨h.alphabet,h.row⟩) hunif hlav
      ((hmem y).mp hy)
    refine ⟨_,⟨a,ha,rfl⟩,ha',?_⟩
    rintro _ ⟨q,hq,rfl⟩ hq'
    refine hs q hq ⟨hg.reflect_function ho hq'.1,?_⟩
    intro i j hij
    exact (hg.embed_subset ho i j).mp (hq'.2 _ _ ((hg.embed_graph ho q i j).mpr hij))
  · rintro _ ⟨g,hg0,rfl⟩
    obtain ⟨N,hN,hreq⟩ := hdom g hg0
    obtain ⟨y,hy,hgy⟩ := he.domination (g := hg.embed ho g) hW ((hg.embed_mem ho N w).mpr hN) (by
      intro i A hiA hiN
      obtain ⟨i,A,hiA',rfl,rfl⟩ := (hg.graph_embed_iff ho E i A).mp hiA
      obtain ⟨t,ht,htg⟩ := hreq i A hiA' (fun e => hiN ((hg.embed_mem ho i N).mpr e))
      exact ⟨_,(hg.embed_mem ho t A).mpr ht,hg.slow_above ho htg⟩)
    exact ⟨y,(hmem y).mpr hy,hgy⟩

end GroundGeneric
end Michael.Internal
