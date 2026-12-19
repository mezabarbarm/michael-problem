module

public import Michael.Model.GroundMichaelAssemblyInsertion
public import Michael.Forcing.GroundRankTableValues
public import Michael.Forcing.GroundReflectedRankTables

/-! # A projected table is exactly the final rank on the reals it reads

The name for the rank is arbitrary. Only in the chosen final generic do we
ask that it evaluate to a function on Baire space. This is why replacing a
missing value by a bounded default in a different generic is harmless.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S q π X w κ Y a z : M} {G : Set M}
  {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
  {hf : GroundProjection π P R Q S} {hs : forcingOrder Q S q}
  {B E J : hg.Extension ho.preorder} {r : GroundName P}

set_option maxHeartbeats 1500000 in
theorem groundRankProjectedStage.rank_iff
    (hz : groundRankProjectedStage P R t Q S q π X w Y a z)
    (ha : groundRankNameStage P R t X κ (ho.check κ).val r.val Y a)
    (hk : ordinalSet κ) (hX : groundProduct X w w)
    (hv : ∀ V, belongs V Y → groundBits P R X V)
    (hJ : ∀ u, belongs u J ↔ ∃ p ∈ G, u = hg.embed ho p)
    (he : groundReadReals (hg.embed ho X) J (hg.embed ho Y) (hg.embed ho w) E)
    (hB : baireSpace B (hg.embed ho w))
    (hr : functionGraph (hg.interpret ho.preorder r) B (hg.embed ho κ))
    {f : hg.Extension ho.preorder}
    {u : (hg.project ho.preorder hf).Extension hs.preorder}
    (hu : GroundRealTrace hg ho (hg.project ho.preorder hf) hs w f u)
    (α : M) :
    graphAt ((hg.project ho.preorder hf).interpret hs.preorder ⟨z,hz.name⟩) u
      ((hg.project ho.preorder hf).embed hs α) ↔
      belongs f E ∧ graphAt (hg.interpret ho.preorder r) f (hg.embed ho α) := by
  let hq := hg.project ho.preorder hf
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  obtain ⟨N,O,A,D,b,β,hN,hO,hb,hOb,_,_,_,_,hpack⟩ := ha
  obtain ⟨N',O',A',D',b',β',hpack',hname⟩ := hz
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hpack.inj hpack'
  have hreal := (hB f).mpr hu.1
  have rank (V : M) (v d : GroundName P) (hv0 : graphAt N V v.val)
      (hd0 : graphAt O V d.val) (ev : hg.interpret ho.preorder v = f) :
      graphAt (hg.interpret ho.preorder r) f (hg.interpret ho.preorder d) := by
    obtain ⟨_,x,hx,hval⟩ := hO.2 V d.val hd0
    have ex : x = v.val := hN.1.single hx hv0
    subst x
    have hv' := groundBoundedNameValue.interpret ho (r := r) (x := v) (y := d) hval hg
    rw [ev] at hv'
    obtain ⟨y,hy,hy',_⟩ := hr.2 f hreal
    exact hv'.2 ⟨y,hy,hy'⟩
  rw [hname.values hN hv hOb (hk.member hb) ho hs hf hg]
  constructor
  · rintro ⟨_,V,hV,v,hv0,d,hd0,htr,γ,_,ed,eγ⟩
    have ev : hg.interpret ho.preorder v = f := htr.symm.unique (hu.graph_trace hX).symm
    have e : α = γ := hq.embed_injective hs eγ
    subst γ
    have hread := (hN.2 V v.val hv0).read_bits (hv V hV) ho hg hJ
    change groundReadBits _ _ _ (hg.interpret ho.preorder v) at hread
    rw [ev] at hread
    exact ⟨(he f).mpr ⟨hu.1,hg.embed ho V,(hg.embed_mem ho V Y).mpr hV,hread⟩,
      ed ▸ rank V v d hv0 hd0 ev⟩
  · rintro ⟨hfe,hα⟩
    obtain ⟨_,V0,hV0,hread⟩ := (he f).mp hfe
    obtain ⟨V,hV,rfl⟩ := (hg.belongs_embed_iff ho V0 Y).mp hV0
    obtain ⟨v,hv0,_⟩ := hN.1.entry hV
    obtain ⟨d,hd0,_⟩ := hO.1.entry hV
    let v' : GroundName P := ⟨v,(hN.2 V v hv0).1⟩
    let d' : GroundName P := ⟨d,(hO.2 V d hd0).1⟩
    have ev : hg.interpret ho.preorder v' = f :=
      ((hN.2 V v hv0).read_bits (hv V hV) ho hg hJ).unique hread
    have ed : hg.interpret ho.preorder d' = hg.embed ho α :=
      hr.single hreal (rank V v' d' hv0 hd0 ev) hα
    have hdb : belongs (hg.interpret ho.preorder d') (hg.embed ho b) :=
      hOb.mem ho hg hd0
    exact ⟨hu.2.1,V,hV,v',hv0,d',hd0,ev.symm ▸ hu.graph_trace hX,α,
      (hg.embed_mem ho α b).mp (ed ▸ hdb),ed,rfl⟩

end Michael.Internal
