module

public import Michael.Forcing.GroundProjectedRankTables

/-! # Exact interpretations of the projected tables -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S q F X w Y N O b z : M} {G : Set M}

theorem groundBitNameFamily.subset (h : groundBitNameFamily P t X Y N)
    (hv : ∀ V, belongs V Y → groundBits P R X V)
    (ho : forcingOrder P R t) (hg : GroundGeneric P R G)
    {V : M} {x : GroundName P} (hx : graphAt N V x.val) :
    isSubset (hg.interpret ho.preorder x) (hg.embed ho X) := by
  obtain ⟨J,hJ⟩ := hg.generic_value ho
  have hr := (h.2 V x.val hx).read_bits (hv V (h.1.domain hx)) ho hg hJ
  exact fun u hu => ((hr u).mp hu).1

theorem groundRankTableName.values (h : groundRankTableName P R t Q S q F X w Y N O b z)
    (hN : groundBitNameFamily P t X Y N)
    (hv : ∀ V, belongs V Y → groundBits P R X V)
    (hO : groundNameFamilyBound P R t b Y O) (hb : ordinalSet b)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S q)
    (hf : GroundProjection F P R Q S) (hg : GroundGeneric P R G) :
    let hq := hg.project ho.preorder hf
    ∀ x y : hq.Extension hs.preorder,
      graphAt (hq.interpret hs.preorder ⟨z,h.name⟩) x y ↔
        functionGraph x (hq.embed hs w) (hq.embed hs w) ∧
        ∃ V, belongs V Y ∧ ∃ a : GroundName P, graphAt N V a.val ∧
          ∃ d : GroundName P, graphAt O V d.val ∧
            GroundSetTrace hg ho hq hs X (hg.interpret ho.preorder a) x ∧
            ∃ α, belongs α b ∧ hg.interpret ho.preorder d = hg.embed ho α ∧ y = hq.embed hs α := by
  dsimp only
  let hq := hg.project ho.preorder hf
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  obtain ⟨A,D,a,d,hA,hD,ha,hd,hz⟩ := h
  have htable := hz.interpret hs ha.2.2.1 hd.2.2.1 hq
  intro x y
  rw [htable.at_iff]
  refine and_congr_right fun hx => ⟨?_,?_⟩
  · rintro ⟨v,hvx,hvy⟩
    obtain ⟨V,hV,rfl⟩ := (hq.belongs_embed_iff hs v Y).mp ((ha.function hs hq).domain hvx)
    obtain ⟨a0,ha0,_⟩ := hN.1.entry hV
    obtain ⟨d0,hd0,_⟩ := hO.1.entry hV
    let a' : GroundName P := ⟨a0,(hN.2 V a0 ha0).1⟩
    let d' : GroundName P := ⟨d0,(hO.2 V d0 hd0).1⟩
    obtain ⟨a1,ha1,_⟩ := hA.1.entry hV
    obtain ⟨d1,hd1,_⟩ := hD.1.entry hV
    let aq : GroundName Q := ⟨a1,hA.name ha1⟩
    let dq : GroundName Q := ⟨d1,hD.name hd1⟩
    have ex : hq.interpret hs.preorder aq = x := (ha.function hs hq).single
      (ha.value hs hq ha1) hvx
    have ey : hq.interpret hs.preorder dq = y := (hd.function hs hq).single
      (hd.value hs hq hd1) hvy
    have hxtrace := hA.trace hN.1 hf ho hs (x := a') (z := aq) ha0 ha1 hg
      (hN.subset hv ho hg ha0)
    have hytrace := hD.trace hO.1 hf ho hs (x := d') (z := dq) hd0 hd1 hg
      (hO.subset ho hb hg hd0)
    obtain ⟨α,hα,eα⟩ := (hg.belongs_embed_iff ho (hg.interpret ho.preorder d') b).mp
      (hO.mem ho hg hd0)
    refine ⟨V,hV,a',ha0,d',hd0,ex ▸ hxtrace,α,hα,eα,?_⟩
    exact ey.symm.trans (hytrace.old eα)
  · rintro ⟨V,hV,a',ha0,d',hd0,hxtrace,α,hα,eα,ey⟩
    obtain ⟨a1,ha1,_⟩ := hA.1.entry hV
    obtain ⟨d1,hd1,_⟩ := hD.1.entry hV
    let aq : GroundName Q := ⟨a1,hA.name ha1⟩
    let dq : GroundName Q := ⟨d1,hD.name hd1⟩
    have haTrace := hA.trace hN.1 hf ho hs (x := a') (z := aq) ha0 ha1 hg
      (hN.subset hv ho hg ha0)
    have hdTrace := hD.trace hO.1 hf ho hs (x := d') (z := dq) hd0 hd1 hg
      (hO.subset ho hb hg hd0)
    have ex : hq.interpret hs.preorder aq = x := haTrace.unique hxtrace
    have ed : hq.interpret hs.preorder dq = y := (hdTrace.old eα).trans ey.symm
    exact ⟨hq.embed hs V,ex ▸ ha.value hs hq ha1,ed ▸ hd.value hs hq hd1⟩

end Michael.Internal
