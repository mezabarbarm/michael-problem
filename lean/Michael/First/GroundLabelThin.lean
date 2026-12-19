module

public import Michael.First.GroundLabelPalette

/-!
# Narrowing the colors of an unbounded first projection

The selected blocks still form a splitting certificate. A limit of the
chosen branches has its color in the slalom because its long initial
segments coincide with initial segments of distinguished colors.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w X R p T B C U A b g I V : M}

theorem groundLabelAnchors.prune (H : groundLabelAnchors w X R p T B C U A)
    (hb : belongs b U) (hg : groundWidth w g) :
    ∃ I V, groundSlalom w g I ∧ groundLabelCertificate w X R p T V ∧
      ∀ s, belongs s V → groundPaletteIn A I s := by
  obtain ⟨I,hI,hb',hsel⟩ := H.select hb hg
  obtain ⟨V,hV⟩ := ground_separate U (groundPaletteInF 0 1 2) ![A,I]
  simp only [realize_groundPaletteIn] at hV
  change ∀ s, belongs s V ↔ belongs s U ∧ groundPaletteIn A I s at hV
  refine ⟨I,V,hI,⟨fun _ h => ((H.wide _).mp ((hV _).mp h).1).1,
    ⟨b,(hV _).mpr ⟨hb,hb'⟩⟩,?_⟩,fun _ h => ((hV _).mp h).2⟩
  intro s hs
  obtain ⟨hs',k,y,hy,hcov⟩ := (hV _).mp hs
  obtain ⟨hk,hkm,_,happ⟩ := H.anchor s k y hy
  refine ⟨?_,fun m hm => ⟨k,hk,hkm _ hm,?_⟩⟩
  · obtain ⟨_,⟨x,z,_,hcore,_⟩,_⟩ := happ k k hk hk
    exact ⟨x,z,hcore.1⟩
  · intro j hj
    obtain ⟨t,ht,ht',hjump⟩ := hsel _ _ _ hs' hy hcov j hj
    exact ⟨t,(hV _).mpr ⟨ht,ht'⟩,hjump⟩

theorem groundLabelAnchors.limit (H : groundLabelAnchors w X R p T B C U A)
    (hcl : groundLabelSectionClosed w X R p) (hc : groundLabelCertificate w X R p T V)
    (hin : ∀ s, belongs s V → groundPaletteIn A I s) {f : M} (hf : belongs f X) :
    ∃ x z y, belongs x X ∧ belongs z X ∧ atomLookup R p x z ∧ graphAt C z y ∧
      groundSlalomCovers I y ∧ groundLabelEscapes x f w := by
  have hw := H.omega
  have hX := H.baire
  obtain ⟨F,hF,hchain,hgain⟩ := hc.chain hw hX H.blocks hf
  obtain ⟨x,z,hx,hz,hlim⟩ := hc.limit hw hX H.blocks hF hchain
  have hR : atomLookup R p x z := by
    apply hcl x z hx hz
    intro i hi
    obtain ⟨b,hb,hb',_⟩ := hF.2 i hi
    obtain ⟨m,_,hm⟩ := (H.blocks b).mp (hc.1 _ hb)
    have him := (hchain i hi b hb').1 m hm
    obtain ⟨u,v,hu,hv,huv,hcell⟩ := (hc.2.2 b hb).1
    obtain ⟨hxu,hzv⟩ := (hlim i b hb').agree hX hm hx hz hu hv hcell
    exact ⟨u,v,hu,hv,huv,fun j hj => hxu _ (him _ hj),fun j hj => hzv _ (him _ hj)⟩
  obtain ⟨y,hy⟩ := H.paint.read x z hx hz hR
  refine ⟨x,z,y,hx,hz,hR,hy,?_,?_⟩
  · intro i a D ha hD
    have hi := functionOn.domain (f := y) (A := w) ⟨B,H.paint.typed _ _ hy⟩ ha
    obtain ⟨j,hj,hij⟩ := hw.1.2 i hi
    obtain ⟨n,hn,hmod⟩ := H.paint.modulus j hj
    obtain ⟨b,hb,hb',_⟩ := hF.2 n hn
    obtain ⟨m,_,hm⟩ := (H.blocks b).mp (hc.1 _ hb)
    have hnm := (hchain _ hn b hb').1 m hm
    obtain ⟨k,v,hv,hcov⟩ := hin _ hb
    have hsame := H.fixed hv hj hn hm hnm hmod hx hz (hlim _ _ hb') hy
    exact hcov i a D ((hsame i ((hij i).mpr (.inr rfl)) a).mpr ha) hD
  · intro i hi
    obtain ⟨l,hl,hil⟩ := hw.1.2 _ hi
    obtain ⟨b,_,hb,_⟩ := hF.2 i hi
    obtain ⟨c,_,hc',_⟩ := hF.2 l hl
    obtain ⟨m,k,j,hm,hk,hmk,hj,hjump⟩ := hgain i l b c hil hb hc'
    have him := (hchain i hi b hb).1 m hm
    obtain ⟨a,_,ha,_⟩ := ((hX _).mp hx).2 k hk
    have hja := hjump.2.2 x z hx hz (hlim _ _ hc') a ha
    exact ⟨k,hk,fun u hu => hmk _ (him _ hu),fun hle => ground_not_self j (hle a j ha hj j hja)⟩

theorem groundLabelLarge.narrow (hw : omegaSet w) (hX : groundFunctions X w w)
    (h : groundLabelLarge w X R p) (hcl : groundLabelSectionClosed w X R p)
    (hC : groundLabelPaint w X R p B C) (hg : groundWidth w g) :
    ∃ I, groundSlalom w g I ∧ ∀ f, belongs f X →
      ∃ x z y, belongs x X ∧ belongs z X ∧ atomLookup R p x z ∧ graphAt C z y ∧
        groundSlalomCovers I y ∧ groundLabelEscapes x f w := by
  obtain ⟨T,hT⟩ := ground_label_blocks hw
  obtain ⟨U,A,H⟩ := ground_label_anchors hw hX hT hC
  obtain ⟨b,hb,hb'⟩ := hT.root hw
  have hwide : groundLabelWide w X R p b := by
    intro f hf
    obtain ⟨x,z,hx,hz,hR,hfx⟩ := h _ hf
    exact ⟨x,z,⟨hx,hz,hR,hb' _ _⟩,hfx⟩
  obtain ⟨I,V,hI,hc,hin⟩ := H.prune ((H.wide _).mpr ⟨hb,hwide⟩) hg
  exact ⟨I,hI,fun _ hf => H.limit hcl hc hin hf⟩

end Michael.Internal
