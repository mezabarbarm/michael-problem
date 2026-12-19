module

public import Michael.Model.GroundSumTagRecord
public import Michael.Forcing.GroundRealAbsolute

/-! # Hitting every old closed cut with a prescribed ground tag

The tag and the later insertion parameter need not coincide. Every nonempty
tag leads to the same label order. The insertion parameter can be a new real:
only its appearance in the prefix is needed. No choice of an externally
generic filter is made in the density argument.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
  {P R b w W K κ I C T H Z t δ F j s α : M}
  {G : Set M} {hg : GroundGeneric H Z G} {ho : forcingOrder H Z t}

theorem groundSumIteration.splice_tag
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper H Z w)
    (hδ : belongs δ κ) (hj : isEmptySet j ∨ groundMonPlus w j)
    (hsH : belongs s H) (hcut : ∀ l, groundActive s l → belongs l δ) :
    ∃ r, belongs r H ∧ graphAt Z r s ∧ groundTagRecord T C w K j δ r ∧
      ∀ a, groundRestriction a s δ → groundRestriction a r δ := by
  obtain ⟨P,R,b,F,hf⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hδ
  obtain ⟨S,Q,V,m,Y,i,g,hS,hg,hY,hstep,hst⟩ := h.stage hδ hf
  obtain ⟨hz,J,B,U,v,d,hJ,hi,hB,hU,hv,hrv,hd,ht⟩ := hst
  obtain ⟨x,hx,z,hz',hforce⟩ := h.tag_letter hs hp hδ hf hstep hz hJ hB hU hd
    hf.order.2.2.2.1 (hf.order.check j) (by
      intro G hg _
      exact hj.imp (hg.embed_empty hf.order) (hg.embed_monPlus hf.order))
  obtain ⟨a,ha,hsa,_⟩ := hf.proj.graph.2 _ hsH
  obtain ⟨e,he⟩ := ground_successor δ
  have heκ := hs.second.limit hs.size hδ he
  obtain ⟨u,⟨hu,hau,hux⟩,_⟩ := ((hf.histories a).mp ha).append hs.omega he hY hx
  obtain ⟨r,⟨hr,hur,_,_⟩,_⟩ := hu.extend hs.omega hs.alphabet
    (show isSubset κ κ from fun _ => id) (hs.second.cardinal.1.1 e heκ)
  have hrH := (h.2.2.1 r).mpr hr
  have hδt := (hs.second.cardinal.1.member hδ).1
  have hra := (hf.restrict.at_iff h.2.2.1 hrH a).mpr (hau.trans hur)
  refine ⟨r,hrH,hf.below_supported h.1 h.2.2.1 h.2.2.2.1 hδt hra hsa hcut
    (hf.order.1 a ha),?_,?_⟩
  · exact ⟨P,R,b,Q,V,m,Y,i,g,S,x,hf.histories,hf.relation,hf.blank,hf.order,hY,hg,hS,
      hstep,hux.mono hur.2,hz,J,B,U,v,d,z,_,hJ,hi,hB,hU,hv,hrv,hd,ht,hz',
      hf.order.checked j,hforce⟩
  · intro a' ha'
    obtain rfl := ha'.unique ((h.2.2.1 s).mp hsH).1.1 (hf.restrict.2 s a hsa)
    exact hau.trans hur

theorem groundSumIteration.hits_tag_above
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper H Z w)
    (hg : GroundGeneric H Z G) (hj : isEmptySet j ∨ groundMonPlus w j) (hα : belongs α κ) :
    groundHitsOldCuts w κ fun δ =>
      belongs α δ ∧ ∃ s ∈ G, groundTagRecord T C w K j δ s := by
  intro f hf
  obtain ⟨D,hD⟩ := ground_separate H groundTagCutF ![T,C,w,K,j,κ,α,f]
  simp only [realize_groundTagCut] at hD
  have hd : groundDense H Z D := by
    refine ⟨fun s hs => ((hD s).mp hs).1,?_⟩
    intro s hsH
    have hs' := (h.2.2.1 s).mp hsH
    obtain ⟨A,hA,ha⟩ := hs'.2
    have hwK : embeds w K := embeds.subset
      (hs.first.cardinal.1.1 _ (hs.first.above hs.omega.ordinal))
    obtain ⟨β,hβ,hsub⟩ := hs.second.bound_subset hs.size (ha.trans hwK) hA.subset
    obtain ⟨γ,hγ,hαγ,hβγ⟩ := hs.second.pair_bound hs.size hα hβ
    obtain ⟨δ,hδ,hγδ,hc,hcl⟩ := hs.second.closed_point_above hs.size hs.first hs.omega hγ hf
    have hδt := (hs.second.cardinal.1.member hδ).1
    have hcut (l : M) (hl : groundActive s l) : belongs l δ := by
      have hlκ : belongs l κ := by
        obtain ⟨x,hx,_⟩ := hl
        exact hs'.1.1.domain hx
      exact hδt β (hδt γ hγδ β hβγ) l (hsub l ((hA l).mpr ⟨hlκ,hl⟩))
    obtain ⟨r,hr,hrs,hrec,_⟩ := h.splice_tag hs hp hδ hj hsH hcut
    exact ⟨r,(hD r).mpr ⟨hr,δ,hδ,hδt γ hγδ α hαγ,hc,hcl,hrec⟩,hrs⟩
  obtain ⟨s,hsG,hsD⟩ := hg.meet D hd
  obtain ⟨_,δ,hδ,hαδ,hc,hcl,hrec⟩ := (hD s).mp hsD
  exact ⟨δ,hδ,hc,hcl,hαδ,s,hsG,hrec⟩

/-- Every real of the final extension is present at a chosen cut. The tag
is a fixed ground element, but the real need not belong to the ground. -/
theorem groundSumIteration.hits_tag_with_real
    (h : groundSumIteration w K κ C T H Z t)
    (hs : groundIndexSystem w W K κ I C) (hp : groundProper H Z w)
    (hj : isEmptySet j ∨ groundMonPlus w j)
    {a : hg.Extension ho.preorder} (ha : groundMonPlus (hg.embed ho w) a) :
    groundHitsOldCuts w κ fun δ =>
      (∃ s ∈ G, groundTagRecord T C w K j δ s) ∧
      ∀ P R b F, (hf : groundPrefixStage H Z T C w δ P R b F) →
        let hq := hg.project ho.preorder hf.proj
        ∃ z, GroundRealTrace hq hf.order hg ho w z a ∧ groundMonPlus (hq.embed hf.order w) z := by
  obtain ⟨α,hα,hcap⟩ := hs.real_capture h.1 h.2.2.1 h.2.2.2.1 ho (h.chain hs hp) hg ha.1
  intro f hf
  obtain ⟨δ,hδ,hc,hcl,hαδ,hrec⟩ := h.hits_tag_above hs hp hg hj hα f hf
  refine ⟨δ,hδ,hc,hcl,hrec,?_⟩
  intro P R b F hP
  obtain ⟨z,hz,hze⟩ := hcap δ hδ ((hs.second.cardinal.1.member hδ).1 α hαδ) P R b F hP
  have tr : GroundRealTrace hg ho (hg.project ho.preorder hP.proj) hP.order w a z :=
    ⟨ha.1,hz,hze⟩
  exact ⟨z,tr.symm,tr.monPlus ha⟩

end Michael.Internal
