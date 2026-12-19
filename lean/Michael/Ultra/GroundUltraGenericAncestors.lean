module

public import Michael.Ultra.GroundUltraGenericEvaluation
public import Michael.Ultra.GroundUltraAncestorFusion

/-! # A tree chosen at the actual edge belongs to the generic filter

The branch determines an edge by a common stronger condition whose stem
already contains it. Respect of that one ancestor by every node gives
an inclusion of the entire stronger condition in the chosen old tree.
In particular, meeting the branch is not mistaken for filter membership.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

namespace GroundGeneric
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
variable {Q F : M} {z : hg.Extension ho.preorder}

/-- An old prefix of the embedded stem is exactly a restriction of the
branch, at any index inside that stem. -/
theorem ultra_prefix_iff (hz : hg.ultraBranch ho w Ω L U z)
    {K u n : M} (hKG : K ∈ G) (hu : groundUltraTree Ω w L U u K)
    (hf : functionOn u n) (hin : isSubset i n) :
    groundRestriction (hg.embed ho s) z (hg.embed ho i) ↔ groundRestriction s u i := by
  let _ := hg.zfc ho
  refine ⟨?_,hz.stem_restrict hKG hu⟩
  intro hs
  obtain ⟨b,hb,_⟩ := hf.restrict hin
  obtain rfl := hg.embed_injective ho
    (hs.unique (show functionOn z _ from ⟨_,hz.fn⟩) (hz.stem_restrict hKG hu hb))
  exact hb

set_option maxHeartbeats 850000 in
theorem ultra_ancestor_generic (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    (hz : hg.ultraBranch ho w Ω L U z) (hQG : Q ∈ G)
    (hQT : isSubset Q T) (hF : functionOn F T)
    (hFt : ∀ v V, graphAt F v V → groundUltraTree Ω w L U v V ∧ isSubset V T)
    (hres : ∀ u, belongs u Q → groundTreeRespects T F u)
    (hi : belongs i w) (hie : graphAt z (hg.embed ho i) (hg.embed ho e))
    (hs : groundRestriction (hg.embed ho s) z (hg.embed ho i)) (hsQ : belongs s Q) :
    ∃ v V, belongs v Q ∧ groundUltraNext Ω s e v ∧ graphAt v i e ∧
      groundRestriction s v i ∧ graphAt F v V ∧ V ∈ G := by
  obtain ⟨_,_,_,_,_,hp,hr,_⟩ := h
  obtain ⟨b,hQ⟩ := (hp Q).mp (hg.domain hQG)
  obtain ⟨i',e',⟨J,hJG,a,ha,hae⟩,eq,eq'⟩ := (hz.reads _ _).mp hie
  obtain rfl := hg.embed_injective ho eq
  obtain rfl := hg.embed_injective ho eq'
  obtain ⟨K,hKG,hKQ,hKJ⟩ := hg.directed hQG hJG
  obtain ⟨u,hU⟩ := (hp K).mp (hg.domain hKG)
  have hKsub := ((hr.at_iff K Q).mp hKQ).2.2
  have hue := hae.mono (ha.2 u (((hr.at_iff K J).mp hKJ).2.2 _ hU.1)).1
  obtain ⟨n,hn,hun⟩ := (hU.2 u hU.1).2.1.1
  have hon : functionOn u n := ⟨_,hun⟩
  have hin := hon.domain hue
  obtain ⟨j,hj,hij⟩ := hw.1.2 i hi
  have hjn : isSubset j n := by
    intro k hk
    rcases (hij k).mp hk with e|rfl
    · exact (hw.member_ordinal hn).1 i hin k e
    · exact hin
  obtain ⟨v,hvw,hv⟩ := groundFiniteSequence.restrict hun hjn hj
  have hve := (hv.at_iff hon ((hij i).mpr (.inr rfl)) e).mpr hue
  obtain ⟨s',hsw,hsv⟩ := hv.1.restrict (show isSubset i j from
    fun k hk => (hij k).mpr (.inl hk))
  have hsu := (hg.ultra_prefix_iff ho hz hKG hU hon ((hw.member_ordinal hn).1 i hin)).mp hs
  obtain rfl := hsu.unique hon (hsw.trans hv)
  have hvQ := (hQ.2 u (hKsub u hU.1)).2.2.1 v hvw
    (fun x hx => hsw.2 x ((hQ.2 s hsQ).1 x hx)) hv.2
  have hvT := hQT v hvQ
  obtain ⟨V,hvV,_⟩ := hF.entry hvT
  have hKV : isSubset K V := by
    intro x hx
    exact hres x (hKsub x hx) v V hvT (fun p hp => (hU.2 x hx).1 p (hv.2 p hp)) hvV
  have hVG := hg.upward hKG ((hr.at_iff K V).mpr
    ⟨hg.domain hKG,(hp V).mpr ⟨v,(hFt v V hvV).1⟩,hKV⟩)
  obtain ⟨_,_,hsf⟩ := (hQ.2 s hsQ).2.1.1
  obtain ⟨_,_,hvf⟩ := hvw
  obtain ⟨_,hsi⟩ := hsw.1
  obtain ⟨_,hvj⟩ := hv.1
  have hs' : functionGraph s i Ω := hsf.domain_unique hsi ▸ hsf
  have hv' : functionGraph v j Ω := hvf.domain_unique hvj ▸ hvf
  exact ⟨v,V,hvQ,⟨i,j,hs',hij,hv',hsw.2,hve⟩,hve,hsw,hvV,hVG⟩

end GroundGeneric
end Michael.Internal
