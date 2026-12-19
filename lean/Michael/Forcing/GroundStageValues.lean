module

public import Michael.Forcing.GroundReadFamilies

/-! # Values of the uniform families are exactly the prefix reals -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b F w κ C T β X Y V W D : M} {G : Set M}

theorem groundStageBitCover.meet (h : groundStageBitCover P R X β Y)
    (hg : GroundGeneric P R G) (ho : preorderOn P R)
    (hv : groundBits P R X V) (hat : groundAtBits P β V) :
    ∃ q ∈ G, ∃ W, belongs W Y ∧ groundBits P R X W ∧ groundBitAgree R q V W := by
  obtain ⟨D,hD⟩ := ground_separate P (exQ (belongsF 6 3 ⊓
    (groundBitsF 0 1 2 6 ⊓ groundBitAgreeF 1 5 4 6))) ![P,R,X,Y,V]
  have hd (q : M) : belongs q D ↔ belongs q P ∧
      ∃ W, belongs W Y ∧ groundBits P R X W ∧ groundBitAgree R q V W := by
    simp only [hD,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_groundBits,realize_groundBitAgree]
    rfl
  have hden : groundDense P R D := by
    refine ⟨fun q hq => ((hd q).mp hq).1,fun p hp => ?_⟩
    obtain ⟨q,hq,hq'⟩ := h V hv hat p hp
    exact ⟨q,(hd q).mpr ⟨(ho.2.1 _ _ hq).1,hq'⟩,hq⟩
  obtain ⟨q,hq,hqd⟩ := hg.meet D hden
  exact ⟨q,hq,((hd q).mp hqd).2⟩

theorem groundBitTransport.trace (h : groundBitTransport F V W)
    (hf : GroundProjection F P R Q S) (ho : forcingOrder P R t)
    (hs : forcingOrder Q S b) (hg : GroundGeneric P R G)
    (hv : groundBits P R X V) (hw : groundBits Q S X W)
    {J Z : hg.Extension ho.preorder}
    {Jq Zq : (hg.project ho.preorder hf).Extension hs.preorder}
    (hJ : ∀ u, belongs u J ↔ ∃ p ∈ G, u = hg.embed ho p)
    (hJq : ∀ u, belongs u Jq ↔ ∃ q, (∃ p ∈ G, graphAt F p q) ∧
      u = (hg.project ho.preorder hf).embed hs q)
    (hz : groundReadBits (hg.embed ho X) J (hg.embed ho V) Z)
    (hzq : groundReadBits ((hg.project ho.preorder hf).embed hs X) Jq
      ((hg.project ho.preorder hf).embed hs W) Zq) :
    GroundSetTrace hg ho (hg.project ho.preorder hf) hs X Z Zq := by
  let hq := hg.project ho.preorder hf
  refine ⟨fun z h => ((hz z).mp h).1,fun z h => ((hzq z).mp h).1,?_⟩
  intro i hi
  rw [hg.read_bits_at ho hJ hz hi,
    hq.read_bits_at hs (J := {q | ∃ p ∈ G, graphAt F p q}) hJq hzq hi]
  constructor
  · rintro ⟨A,hA,p,hp,hpA⟩
    obtain ⟨B,hB,_⟩ := hw.1.entry hi
    obtain ⟨q,_,hpq,_⟩ := hf.graph.2 p (hg.domain hp)
    exact ⟨B,hB,q,⟨p,hp,hpq⟩,(h i A B hA hB p q hpq).mp hpA⟩
  · rintro ⟨B,hB,q,⟨p,hp,hpq⟩,hqB⟩
    obtain ⟨A,hA,_⟩ := hv.1.entry hi
    exact ⟨A,hA,p,hp,(h i A B hA hB p q hpq).mpr hqB⟩

theorem groundReadReals.prefix_iff
    (hf : groundPrefixStage P R T C w β Q S b F) (hh : groundHistories P κ C w)
    (ho : forcingOrder P R t) (hg : GroundGeneric P R G)
    (hd : groundProduct D w w) (hy : groundStageBitFamily P R D β Y)
    {J E : hg.Extension ho.preorder}
    (hJ : ∀ u, belongs u J ↔ ∃ p ∈ G, u = hg.embed ho p)
    (he : groundReadReals (hg.embed ho D) J (hg.embed ho Y) (hg.embed ho w) E)
    (f : hg.Extension ho.preorder) :
    belongs f E ↔ ∃ z : (hg.project ho.preorder hf.proj).Extension hf.order.preorder,
      GroundRealTrace hg ho (hg.project ho.preorder hf.proj) hf.order w f z := by
  let _ := hg.zfc ho
  let hq := hg.project ho.preorder hf.proj
  let _ := hq.zfc hf.order
  obtain ⟨Jq,hJq⟩ := hq.generic_value hf.order
  constructor
  · intro hfe
    obtain ⟨hff,V,hV,hread⟩ := (he f).mp hfe
    obtain ⟨V,hV0,rfl⟩ := (hg.belongs_embed_iff ho V Y).mp hV
    obtain ⟨hv,hat⟩ := hy.2 V hV0
    have ff : functionOn F P := ⟨Q,hf.proj.graph⟩
    obtain ⟨W,hw,hvw⟩ := hf.project_bits_on ho.preorder hv
      (fun i A hA r s a hr hs => hat i A hA r s a (ff.domain hr) (ff.domain hs)
        (hf.restrict.2 _ _ hr) (hf.restrict.2 _ _ hs))
    obtain ⟨z,hz,_⟩ := ground_read_bits (hq.embed hf.order D) Jq (hq.embed hf.order W)
    have ht := hvw.trace hf.proj ho hf.order hg hv hw hJ hJq hread hz
    obtain ⟨hzf,hze⟩ := hg.function_of_trace ho hq hf.order hd ht.2.1 ht.2.2 hff
    exact ⟨z,hff,hzf,hze⟩
  · rintro ⟨z,hz⟩
    have htrace := hz.graph_trace hd
    obtain ⟨W,hw,hr⟩ := hq.bits_of_subset hf.order htrace.2.1
    obtain ⟨V,hv,hvw⟩ := hf.proj.lift_bits ho.preorder hw
    obtain ⟨f',hf',_⟩ := ground_read_bits (hg.embed ho D) J (hg.embed ho V)
    have htrace' := hvw.trace hf.proj ho hf.order hg hv hw hJ hJq hf' (hr Jq hJq)
    have hff' : f' = f := htrace'.symm.unique htrace.symm
    obtain ⟨p,hp,V',hV',hv',ha⟩ := hy.1.meet hg ho.preorder hv (hvw.at_stage hf hh hv hw)
    have hread := hg.bits_transfer ho hv hv' hp ha hJ (hff' ▸ hf')
    exact (he f).mpr ⟨hz.1,hg.embed ho V',(hg.embed_mem ho V' Y).mpr hV',hread⟩

end Michael.Internal
