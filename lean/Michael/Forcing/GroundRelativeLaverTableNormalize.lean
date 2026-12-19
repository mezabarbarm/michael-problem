module

public import Michael.Forcing.GroundRelativeLaverTableCarrier
public import Michael.Forcing.GroundNamedBits

/-! # A normalized name chosen before the generic

For an arbitrary name Y, when Y is a slalom, N denotes its exact
intersection with the old alphabet, row by row. The same N works
in every generic. No assumption on Y is needed to choose N.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t w I H X U x d f g E Y A T J z : M}


variable {B C D N V : M}

def groundLaverClipSpec (w g X E Y N : M) : Prop :=
  groundSlalom w g Y → isSubset N X ∧ groundSlalom w g N ∧
    ∀ i U, graphAt N i U → groundLabelPacketClip E Y i U

def groundLaverClipSpecF : Code 6 :=
  impQ (groundSlalomF 0 1 4) (isSubsetF 5 2 ⊓ (groundSlalomF 0 1 5 ⊓
    allQ (allQ (impQ (graphAtF 5 6 7) (groundLabelPacketClipF 3 4 6 7)))))

theorem realize_groundLaverClipSpec (a : Empty → M) (v : Fin 6 → M) :
    groundLaverClipSpecF.Realize a v ↔ groundLaverClipSpec (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  simp only [groundLaverClipSpecF,groundLaverClipSpec,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundSlalom,realize_isSubset,
    realize_graphAt,realize_groundLabelPacketClip]
  rfl

variable [M ⊨ ZFC.theory]

theorem GroundGeneric.laver_clip_spec {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hpk : groundLabelPackets w B E g C D) (hx : groundProduct X w C)
    (Y : hg.Extension ho.preorder) :
    ∃ N, groundLaverClipSpec (hg.embed ho w) (hg.embed ho g) (hg.embed ho X)
      (hg.embed ho E) Y N := by
  let _ := hg.zfc ho
  by_cases hy : groundSlalom (hg.embed ho w) (hg.embed ho g) Y
  · obtain ⟨N,hN,he⟩ := hg.clip_old_packets ho hpk hy
    refine ⟨N,fun _ => ⟨fun z hz => (hg.embed_product ho hx z).mpr (hN.1.1 z hz),
      ⟨⟨_,hN.1⟩,?_⟩,he⟩⟩
    intro i U hu a ha
    obtain ⟨S,V,_,hv,hU⟩ := he _ _ hu
    exact (hy.2 i V hv a ha).of_subset (fun z hz => ((hU z).mp hz).2)
  · exact ⟨Y,fun h => (hy h).elim⟩

variable [Countable M]

theorem groundLaverCarrier.normalize (h : groundLaverCarrier P t w B C X I)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hE : groundLabelAlphabet w B E)
    (hf : groundWidth w f) (hg : groundWidth w g) (Y : GroundName P) :
    ∃ x, belongs x I ∧ ∃ N : GroundName P, groundLaverIndex x f g E N.val ∧
      ∀ (G : Set M) (hG : GroundGeneric P R G),
        groundLaverClipSpec (hG.embed ho w) (hG.embed ho g) (hG.embed ho X) (hG.embed ho E)
          (hG.interpret ho.preorder Y) (hG.interpret ho.preorder N) := by
  obtain ⟨C',D,hpk⟩ := hE.packets hw hg
  obtain rfl : C' = C := extensionality fun y => (hpk.powerset y).trans (h.1 y).symm
  let v : Fin 5 → GroundName P := ![ho.check w,ho.check g,ho.check X,ho.check E,Y]
  obtain ⟨a,ha⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1 groundLaverClipSpecF v (by
    intro G hG _
    simp only [realize_groundLaverClipSpec]
    exact hG.laver_clip_spec ho hpk h.2.1 (hG.interpret ho.preorder Y))
  obtain ⟨V,hv⟩ := ground_named_bits ho X a.val
  obtain ⟨y,hn⟩ := ground_bits_name ho hv.1
  obtain ⟨x,hx⟩ := groundLaverIndex.exists_code f g E y
  refine ⟨x,h.2.2 _ _ _ _ _ _ hf hg hE hn hx,⟨y,hn.1⟩,hx,?_⟩
  intro G hG hy
  let _ := hG.zfc ho
  have hc : groundLaverClipSpec (hG.embed ho w) (hG.embed ho g) (hG.embed ho X)
      (hG.embed ho E) (hG.interpret ho.preorder Y) (hG.interpret ho.preorder a) :=
    (realize_groundLaverClipSpec _ _).mp (ha G hG (hG.top_mem ho))
  obtain ⟨J,hJ⟩ := hG.generic_value ho
  have hr := hv.read ho hG (hc hy).1 hJ
  have he := hn.read_bits hv.1 ho hG hJ
  have eq : hG.interpret ho.preorder ⟨y,hn.1⟩ = hG.interpret ho.preorder a :=
    extensionality fun u => (he u).trans (hr u).symm
  rw [eq]
  exact hc hy

end Michael.Internal
