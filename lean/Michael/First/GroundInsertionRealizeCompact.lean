module

public import Michael.First.GroundInsertionRealizeOutput

/-! # A single nonempty perfect compactum for all ground insertion families

Neither the generic labelling nor the output compactum depends on
the old family Z. The words and the binary cluster point that witness
insertion may, of course, depend on it.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w A B d X L a y S F b c i m t t' f g z N K : M}

theorem groundOutputMap.nonempty (h : groundOutputMap w A B d X L a y S F)
    (hK : groundRange F K) : ∃ f, belongs f K := by
  obtain ⟨e,o,_,_,hB⟩ := h.coding.binary
  obtain ⟨b,hb,_⟩ := ground_definable_function w B (sameF 2 0) ![e]
    (fun _ x => x = e) (fun _ _ => realize_same _ _ _ _)
    (fun _ _ => ⟨e,rfl,fun _ hx => hx⟩) (fun _ _ x hx => (hB x).mpr (.inl hx))
  obtain ⟨f,_,hbf,_⟩ := h.binaryMap.map.2 b ((h.binaryMap.source b).mpr hb)
  exact ⟨f,(hK f).mpr ⟨b,hbf⟩⟩

theorem groundOutputMap.perfect (h : groundOutputMap w A B d X L a y S F)
    (hK : groundRange F K) (hf : belongs f K) (hm : belongs m w) :
    ∃ g, belongs g K ∧ samePrefix f g m ∧ g ≠ f := by
  have H := h.binaryMap
  have hw := H.omega
  obtain ⟨e,o,he,ho,hB⟩ := h.coding.binary
  obtain ⟨b,hbf⟩ := (hK f).mp hf
  have hb := (H.source b).mp ((show functionOn F S from ⟨_,H.map⟩).domain hbf)
  obtain ⟨v,_,hbv,_⟩ := hb.2 m hm
  have alt : ∃ a, belongs a B ∧ a ≠ v := by
    by_cases h : e = v
    · subst v
      exact ⟨o,(hB o).mpr (.inr rfl),fun eq => he e (eq ▸ ((ho e).mpr (.inr rfl)))⟩
    · exact ⟨e,(hB e).mpr (.inl rfl),h⟩
  obtain ⟨r,hr,hne⟩ := alt
  obtain ⟨s,hs,hsb⟩ := ground_graph_restrict b m B (fun j hj => by
    obtain ⟨x,hx,hjx,_⟩ := hb.2 j (hw.transitive m hm j hj)
    exact ⟨x,hx,hjx⟩) (fun j hj _ _ => hb.single (hw.transitive m hm j hj))
  obtain ⟨l,u,hl,hstep,hu,hsu,hur⟩ := groundFiniteSequence.append hw hm hs hr
  obtain ⟨c,hc,huc⟩ := ground_extend_word hw hr hl hu
  obtain ⟨g,_,hcg,_⟩ := H.map.2 c ((H.source c).mpr hc)
  refine ⟨g,(hK g).mpr ⟨c,hcg⟩,H.agree _ _ _ _ _ hbf hcg hm ?_,?_⟩
  · have hsb' : groundRestriction s b m := ⟨⟨_,hs⟩,hsb⟩
    have hsc' : groundRestriction s c m := ⟨⟨_,hs⟩,fun p hp => huc p (hsu p hp)⟩
    exact fun j hj x => (hsb'.at_iff ⟨_,hb⟩ hj x).symm.trans (hsc'.at_iff ⟨_,hc⟩ hj x)
  · intro heq
    subst g
    have hcb := h.reflect hcg hbf (samePrefix.refl f l)
    exact hne (hb.single hm ((hcb m ((hstep m).mpr (.inr rfl)) r).mp (hur.mono huc)) hbv)

theorem groundOutputMap.compact_insert (h : groundOutputMap w A B d X L a y S F)
    (hK : groundRange F K) (hN : belongs N w) (hin : groundLabelInsert w A d a z N y) :
    ∃ f, belongs f K ∧ groundEventuallyLE z f w := by
  obtain ⟨e,o,he,ho,hB⟩ := h.coding.binary
  obtain ⟨b,hb,hb'⟩ := hin.path h.binaryMap.omega he ho hB h.coding.words
  obtain ⟨f,_,hbf,_⟩ := h.binaryMap.map.2 b ((h.binaryMap.source b).mpr hb)
  exact ⟨f,(hK f).mpr ⟨b,hbf⟩,h.inserts hbf hN hb'⟩

variable {D R : M} {G : Set M}

/-- The insertion part for an arbitrary model and an actual generic filter.
The single K is the image of all binary paths. No tail preservation is
assumed here, and this theorem alone does not provide it. -/
theorem GroundGeneric.insertion_compact (hg : GroundGeneric D R G)
    (H : groundLabelOrder w A d X D R) (ha : functionGraph a w w)
    {C : hg.Extension H.order.preorder} (hC : baireSpace C (hg.embed H.order w)) :
    ∃ K, isSubset K C ∧ baireCompact K C (hg.embed H.order w) ∧ (∃ f, belongs f K) ∧
      (∀ f, belongs f K → ∀ m, belongs m (hg.embed H.order w) →
        ∃ g, belongs g K ∧ samePrefix f g m ∧ g ≠ f) ∧
      (∀ f, belongs f K → ∀ i, belongs i (hg.embed H.order w) →
        groundLabelBelow (hg.embed H.order a) i f i) ∧
      (∀ Z, groundInsertionFamily w a Z → ∃ z, belongs z Z ∧ functionGraph z w w ∧
        groundUltraMono z ∧ ∃ f, belongs f K ∧
          groundEventuallyLE (hg.embed H.order z) f (hg.embed H.order w)) ∧
      ∃ y B L S F, hg.realizesLabel H y ∧
        groundOutputMap (hg.embed H.order w) (hg.embed H.order A) B (hg.embed H.order d)
          C L (hg.embed H.order a) y S F ∧ groundRange F K := by
  let _ := hg.zfc H.order
  obtain ⟨y,hy⟩ := hg.generic_label H
  have hspace := hg.label_space_extension H hC
  obtain ⟨e,o,B,he,ho,hB,hA⟩ := hspace.2.1
  obtain ⟨L,hL⟩ := ground_doubling hspace.1
  have hc : groundLabelCoding (hg.embed H.order w) (hg.embed H.order A) B
      (hg.embed H.order d) C L (hg.embed H.order a) y :=
    ⟨hspace,⟨e,o,he,ho,hB⟩,hA,hL,hg.embed_function H.order ha,hy.1⟩
  obtain ⟨S,F,hF⟩ := hc.map
  obtain ⟨K,hK,_⟩ := (show functionOn F S from ⟨_,hF.binaryMap.map⟩).range
  obtain ⟨hsub,hcompact⟩ := hF.binaryMap.compact hK
  refine ⟨K,hsub,hcompact,hF.nonempty hK,fun _ hf _ hm => hF.perfect hK hf hm,?_,?_,
    y,B,L,S,F,hy,hF,hK⟩
  · intro f hf i hi
    obtain ⟨b,hbf⟩ := (hK f).mp hf
    exact hF.lower hbf hi
  · intro Z hZ
    obtain ⟨z,N,hz,hf,hmono,hN,hin⟩ := hy.insertion ha hZ
    exact ⟨z,hz,hf,hmono,hF.compact_insert hK ((hg.embed_mem H.order N w).mpr hN) hin⟩

end Michael.Internal
