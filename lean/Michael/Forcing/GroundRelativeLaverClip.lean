module

public import Michael.Forcing.GroundRelativeLaverGeneric
public import Michael.First.GroundLabelPackets

/-! # Restricting a slalom in the prefix to a word over old finite alphabets -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t w A B g E D C L s W S : M} {G : Set M}

theorem groundDecisionTable.alphabet (h : groundDecisionTable L s w B W)
    (hl : preorderOn S L) (hs : belongs s S) (hfin : groundFiniteRows L s w B W) :
    ∃ E, groundLabelAlphabet w B E ∧ ∀ i V, graphAt E i V → groundPossibilities L s B W i V := by
  obtain ⟨E,hE,he⟩ := ground_uniformize w
    (groundPossibilitiesF 0 1 2 3 4 5) ![L,s,B,W] (by
      intro i _
      simp only [realize_groundPossibilities]
      exact (ground_possibilities L s B W i).exists)
  simp only [realize_groundPossibilities] at he
  change ∀ i V, graphAt E i V → groundPossibilities L s B W i V at he
  refine ⟨E,⟨hE,?_⟩,he⟩
  intro i V hV
  have hi := hE.domain hV
  obtain ⟨r,a,_,hr⟩ := (h i hi).2 s (hl.1 _ hs)
  have hv := he i V hV
  exact ⟨hv.subset,hfin i hi V hv,a,(hv a).mpr ⟨r,hr⟩⟩

namespace GroundGeneric
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

theorem embed_width (h : groundWidth w g) : groundWidth (hg.embed ho w) (hg.embed ho g) := by
  refine ⟨hg.embed_function ho h.1,?_,?_⟩
  · intro i a ha he
    obtain ⟨i,a,ha',rfl,rfl⟩ := (hg.graph_embed_iff ho g i a).mp ha
    exact h.2.1 i a ha' (fun x hx => he _ ((hg.embed_mem ho x a).mpr hx))
  · intro a ha
    obtain ⟨a,ha0,rfl⟩ := (hg.belongs_embed_iff ho a w).mp ha
    obtain ⟨N,hN,hn⟩ := h.2.2 a ha0
    refine ⟨_,(hg.embed_mem ho N w).mpr hN,?_⟩
    intro i b hb hi
    obtain ⟨i,b,hb',rfl,rfl⟩ := (hg.graph_embed_iff ho g i b).mp hb
    exact (hg.embed_subset ho a b).mpr (hn i b hb' (fun e => hi ((hg.embed_mem ho i N).mpr e)))

/-- A finite injection between checked finite sets is coded by a finite
subset of the old product, even if the model is externally ill-founded. -/
theorem reflect_finite_embeds (hw : omegaSet w) (ha : groundFinite A w)
    (hb : groundFinite B w) (h : embeds (hg.embed ho A) (hg.embed ho B)) :
    embeds A B := by
  let _ := hg.zfc ho
  obtain ⟨f,hf,hi⟩ := h
  obtain ⟨U,hU,_⟩ := ground_product A B
  have hfu : isSubset f (hg.embed ho U) := fun z hz =>
    (hg.embed_product ho hU z).mpr (hf.1 z hz)
  obtain ⟨f,rfl,_,_⟩ := hg.finite_subset_old ho hw
    ((hg.embed_finite ho (ha.product hw hb hU)).of_subset hfu) hfu
  refine ⟨f,hg.reflect_function ho hf,?_⟩
  rintro x y z ⟨hx,hy⟩
  exact hg.embed_injective ho (hi _ _ _
    ⟨(hg.embed_graph ho f x z).mpr hx,(hg.embed_graph ho f y z).mpr hy⟩)

/-- No preservation of an infinite powerset is needed. Each clipped
set belongs to its specific finite packet alphabet in the old model. -/
theorem clip_old_packets (h : groundLabelPackets w B E g C D)
    {Y : hg.Extension ho.preorder} (hy : groundSlalom (hg.embed ho w) (hg.embed ho g) Y) :
    ∃ z, groundLabelWord (hg.embed ho w) (hg.embed ho C) (hg.embed ho D) z ∧
      ∀ i U, graphAt z i U → groundLabelPacketClip (hg.embed ho E) Y i U := by
  let _ := hg.zfc ho
  obtain ⟨z,hz,he⟩ := ground_uniformize (hg.embed ho w) (groundLabelPacketClipF 0 1 2 3)
    ![hg.embed ho E,Y] (by
      intro i hi
      obtain ⟨i,hi0,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hi
      obtain ⟨S,hS,_⟩ := h.alphabet.1.entry hi0
      obtain ⟨V,hV,_⟩ := hy.1.entry ((hg.embed_mem ho i w).mpr hi0)
      obtain ⟨U,hU,_⟩ := ground_intersection_set (hg.embed ho S) V
      simp only [realize_groundLabelPacketClip]
      exact ⟨U,_,V,(hg.embed_graph ho E i S).mpr hS,hV,hU⟩)
  simp only [realize_groundLabelPacketClip] at he
  change ∀ i U, graphAt z i U → groundLabelPacketClip (hg.embed ho E) Y i U at he
  have hmem (i U T : hg.Extension ho.preorder) (hu : graphAt z i U)
      (ht : graphAt (hg.embed ho D) i T) : belongs U T := by
    obtain ⟨i,T,ht0,rfl,rfl⟩ := (hg.graph_embed_iff ho D i T).mp ht
    obtain ⟨S,a,hS,ha,hrow⟩ := h.row i T ht0
    obtain ⟨S',V,hS',hV,hU⟩ := he _ _ hu
    obtain ⟨j,S',hj,hej,rfl⟩ := (hg.graph_embed_iff ho E _ S').mp hS'
    obtain rfl := hg.embed_injective ho hej
    obtain rfl := h.alphabet.1.single hS hj
    have hs : isSubset U (hg.embed ho S) := fun _ hx => ((hU _).mp hx).1
    have hfin := (hg.embed_finite ho (h.alphabet.2 i S hS).2.1).of_subset hs
    obtain ⟨U,rfl,hf,hs'⟩ := hg.finite_subset_old ho h.omega hfin hs
    refine (hg.embed_mem ho U T).mpr ((hrow U).mpr ⟨hs',?_⟩)
    apply hg.reflect_finite_embeds ho h.omega hf
      (groundFinite.omega_member (h.width.1.value (h.packets.1.domain ht0) ha))
    exact embeds.of_subset (fun _ hx => ((hU _).mp hx).2)
      (hy.2 _ _ hV _ ((hg.embed_graph ho g i a).mpr ha))
  refine ⟨z,⟨hz.bounded_by ?_,hmem⟩,he⟩
  intro i U hu
  obtain ⟨i,hi,rfl⟩ := (hg.belongs_embed_iff ho i w).mp (hz.domain hu)
  obtain ⟨T,ht,_⟩ := h.packets.1.entry hi
  exact (hg.embed_subset ho T C).mpr (h.packets.2 i T ht).1 U
    (hmem _ _ _ hu ((hg.embed_graph ho D i T).mpr ht))

end GroundGeneric
end Michael.Internal
