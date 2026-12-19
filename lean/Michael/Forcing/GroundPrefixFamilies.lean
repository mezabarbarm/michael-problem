module

public import Michael.Forcing.GroundProjectedBits
public import Michael.Forcing.GroundSetTrace
public import Michael.Forcing.GroundBitCover

/-! # Internal sets of all prefix subsets and prefix reals

The parameter giving the projected generic filter belongs to the final
extension. Replacement there forms the family of values of a ground set
of bit tables. The prefix extension is never treated as a subtype.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t Q S b F X Y w D : M} {G H : Set M}

theorem GroundProjection.subset_family (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b) (hg : GroundGeneric P R G)
    (hc : groundBitCover Q S X Y) :
    ∃ E : hg.Extension ho.preorder, embeds E (hg.embed ho Y) ∧
      ∀ Z, belongs Z E ↔ ∃ V : (hg.project ho.preorder hf).Extension hs.preorder,
        GroundSetTrace hg ho (hg.project ho.preorder hf) hs X Z V := by
  let _ := hg.zfc ho
  let hq := hg.project ho.preorder hf
  let _ := hq.zfc hs
  obtain ⟨J,hJ⟩ := hg.projected_value ho hf
  obtain ⟨Jq,hJq⟩ := hq.generic_value hs
  obtain ⟨E,A,hA,he⟩ := ground_function (hg.embed ho Y)
    (groundReadBitsF 0 1 2 3) ![hg.embed ho X,J] (by
      intro V _
      simp only [realize_groundReadBits]
      exact ground_read_bits (hg.embed ho X) J V)
  simp only [realize_groundReadBits] at he
  have trace {V : M} {Z : hg.Extension ho.preorder} {W : hq.Extension hs.preorder}
      (hz : groundReadBits (hg.embed ho X) J (hg.embed ho V) Z)
      (hw : groundReadBits (hq.embed hs X) Jq (hq.embed hs V) W) :
      GroundSetTrace hg ho hq hs X Z W :=
    ⟨fun z h => ((hz z).mp h).1,fun z h => ((hw z).mp h).1,
      fun a ha => (hg.read_bits_at ho hJ hz ha).trans
        (hq.read_bits_at hs hJq hw ha).symm⟩
  refine ⟨E,hA.reverse,fun Z => ⟨?_,?_⟩⟩
  · intro hZ
    obtain ⟨V,hV,hVZ⟩ := hA.2 Z hZ
    obtain ⟨V,hV0,rfl⟩ := (hg.belongs_embed_iff ho V Y).mp hV
    obtain ⟨W,hW,_⟩ := ground_read_bits (hq.embed hs X) Jq (hq.embed hs V)
    exact ⟨W,trace ((he _ ((hg.embed_mem ho V Y).mpr hV0) Z).mp hVZ) hW⟩
  · rintro ⟨W,hW⟩
    obtain ⟨V,hv,hr⟩ := hq.bits_of_subset hs hW.2.1
    obtain ⟨p,hp,V',hv',hb,ha⟩ := hc.meet hq hs.preorder hv
    have hread := hq.bits_transfer hs hv hb hp ha hJq (hr Jq hJq)
    have hvY := (hg.embed_mem ho V' Y).mpr hv'
    obtain ⟨Z',hZ',hVZ',_⟩ := hA.1.2 _ hvY
    have htrace := trace ((he _ hvY Z').mp hVZ') hread
    exact (htrace.symm.unique hW.symm) ▸ hZ'

theorem GroundRealTrace.graph_trace
    {hg : GroundGeneric P R G} {ho : forcingOrder P R t}
    {hq : GroundGeneric Q S H} {hs : forcingOrder Q S b}
    {f : hg.Extension ho.preorder} {g : hq.Extension hs.preorder}
    (h : GroundRealTrace hg ho hq hs w f g) (hd : groundProduct D w w) :
    GroundSetTrace hg ho hq hs D f g := by
  let _ := hg.zfc ho
  let _ := hq.zfc hs
  have hsub {N : Type u} [language.Structure N] {f w D : N}
      (hf : functionGraph f w w) (hd : groundProduct D w w) : isSubset f D := by
    intro p hp
    obtain ⟨x,hx,y,hy,hp'⟩ := hf.1 p hp
    exact (hd p).mpr ⟨x,hx,y,hy,hp'⟩
  refine ⟨hsub h.1 (hg.embed_product ho hd),hsub h.2.1 (hq.embed_product hs hd),?_⟩
  intro p hp
  obtain ⟨i,hi,j,hj,hpair⟩ := (hd p).mp hp
  rw [← graphAt_iff ((hg.embed_pair ho p i j).mpr hpair),
    ← graphAt_iff ((hq.embed_pair hs p i j).mpr hpair)]
  exact h.2.2 i hi j hj

theorem GroundProjection.real_family (hf : GroundProjection F P R Q S)
    (ho : forcingOrder P R t) (hs : forcingOrder Q S b) (hg : GroundGeneric P R G)
    (hd : groundProduct D w w) (hc : groundBitCover Q S D Y)
    {B : hg.Extension ho.preorder} (hB : baireSpace B (hg.embed ho w)) :
    ∃ E : hg.Extension ho.preorder, isSubset E B ∧ embeds E (hg.embed ho Y) ∧
      ∀ f, belongs f E ↔ ∃ z : (hg.project ho.preorder hf).Extension hs.preorder,
        GroundRealTrace hg ho (hg.project ho.preorder hf) hs w f z := by
  let _ := hg.zfc ho
  let hq := hg.project ho.preorder hf
  let _ := hq.zfc hs
  obtain ⟨A,hA,hAe⟩ := hf.subset_family ho hs hg hc
  obtain ⟨E,hE⟩ := ground_separate A (functionGraphF 1 0 0) ![hg.embed ho w]
  have he (f : hg.Extension ho.preorder) : belongs f E ↔
      belongs f A ∧ functionGraph f (hg.embed ho w) (hg.embed ho w) := by
    simp only [hE,realize_functionGraph]
    rfl
  refine ⟨E,fun f hf => (hB f).mpr ((he f).mp hf).2,
    hA.of_subset (fun f hf => ((he f).mp hf).1),fun f => ⟨?_,?_⟩⟩
  · intro hf
    obtain ⟨hfA,hff⟩ := (he f).mp hf
    obtain ⟨z,hz⟩ := (hAe f).mp hfA
    obtain ⟨hzf,hze⟩ := hg.function_of_trace ho hq hs hd hz.2.1 hz.2.2 hff
    exact ⟨z,hff,hzf,hze⟩
  · rintro ⟨z,hz⟩
    exact (he f).mpr ⟨(hAe f).mpr ⟨z,hz.graph_trace hd⟩,hz.1⟩

end Michael.Internal
