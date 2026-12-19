module

public import Michael.Forcing.GroundCSLaverLayers
public import Michael.Forcing.GroundMasterSystem

/-!
# One closure for the master system and all prefix readings

We may enlarge the ambient parameter set after obtaining the successor
advance operations. The trace of a larger hull on the old parameters
has exactly the same tests for being a master, at every stage. Combining
the enlarged system with the simultaneous reading operation makes the
hull usable for both parts of the limit argument.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K D V A X B E f g d m S : M}

omit [M ⊨ ZFC.theory] in
theorem groundHistoryParameters.cs_widen (ha : groundHistoryParameters κ C w D V A)
    (hAX : isSubset A X) : groundHistoryParameters κ C w D V X :=
  ⟨ha.cuts,ha.stages,fun i hi => hAX i (ha.cut i hi),fun p hp => hAX p (ha.point p hp),
    fun Y hY => hAX Y (ha.sets Y hY),fun F hF => hAX F (ha.relations F hF)⟩

theorem groundHistoryParameters.cs_advance (ha : groundHistoryParameters κ C w D V A)
    (hw : omegaSet w) (hk : ordinalSet κ) (hAX : isSubset A X)
    (hstep : groundClosedSets w A (fun U => ∀ i, belongs i κ → belongs i U →
      groundLayerAdvance T C w i U)) :
    groundClosedSets w X (fun U => ∀ i, belongs i κ → belongs i U →
      groundLayerAdvance T C w i U) := by
  apply (hstep.of_subsets hw hAX).imp
  rintro U _ _ ⟨U',hu,hs⟩ i hi hiU j hj P R hp Q L hq π hπ p hpP hm W hWU hW hden
  have hiD := (ha.cuts i).mpr (.inl hi)
  have hjD := ha.successor hk hi hj
  have hpA := ha.parameters hiD hp.1 R
  have hm' : groundMasterOn P R U' p := by
    intro Y hY hd r hr
    obtain ⟨a,haU,haY,hc⟩ := hm Y ((hu Y).mp hY).1 hd r hr
    exact ⟨a,(hu a).mpr ⟨haU,hpA.1 a (hd.1 a haY)⟩,haY,hc⟩
  have hWA := ha.sets W (fun a he => ha.stage hjD hq.1 a (hW a he))
  obtain ⟨s,hsp,hmS,hh⟩ := hs i hi ((hu i).mpr ⟨hiU,ha.cut i hiD⟩)
    j hj P R hp Q L hq π hπ p hpP hm' W ((hu W).mpr ⟨hWU,hWA⟩) hW hden
  exact ⟨s,hsp,hmS.of_intersection (ha.parameters hjD hq.1 L) hu,hh⟩

variable [Countable M]

theorem groundHistoryParameters.cs_systems (ha : groundHistoryParameters κ C w D V A)
    (hw : omegaSet w) (hk : ordinalSet κ) (hc : groundAlphabet κ K C)
    (ht : groundRules T κ C w)
    (hsep : ∀ i, ordinalSet i → isSubset i κ →
      ∀ P R, groundLayer T C w i P R → separativeOn P R)
    (hstep : groundClosedSets w A (fun U => ∀ i, belongs i κ → belongs i U →
      groundLayerAdvance T C w i U))
    (hl : ∀ i, belongs i κ → ∀ P R, groundLayer T C w i P R → groundLaver P R w)
    (hE : groundLabelAlphabet w B E) (hf : groundWidth w f) (S : M) :
    ∃ X g d m, isSubset A X ∧ transitiveSet X ∧ groundWidth w g ∧ groundWidth w d ∧
      groundLaverCutoffs w d m ∧
      (∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a) ∧
      groundClosedSets w X (fun U => groundMasterSystem T C w κ K U ∧
        ∀ i, belongs i κ → belongs i U → ∀ P R, groundLayer T C w i P R →
          ∃ t, ∃ ho : forcingOrder P R t, groundCSRead ho w g d E S U) := by
  obtain ⟨g,hg,hfg⟩ := groundWidth.sqrt hw hf
  obtain ⟨h,hh,hgh⟩ := groundWidth.sqrt hw hg
  obtain ⟨d,hd,hhd⟩ := groundWidth.sqrt hw hh
  obtain ⟨m,hm⟩ := groundWidth.cutoffs hw hd
  have hl' : ∀ i, belongs i κ → ∃ P R t, groundLayer T C w i P R ∧
      forcingOrder P R t ∧ groundLaver P R w := by
    intro i hi
    obtain ⟨P,R,t,hP,hR,_,ho⟩ := ht.order hc (hk.1 i hi) (hk.member hi).1
    exact ⟨P,R,t,⟨hP,hR⟩,ho,hl i hi P R ⟨hP,hR⟩⟩
  obtain ⟨X,hAX,hX,hread⟩ := groundCSRead.layers hw hE hg hh hd hgh hhd hl' S A
  have hsys := (ha.cs_widen hAX).systems hw hk hc ht hsep (ha.cs_advance hw hk hAX hstep)
  exact ⟨X,g,d,m,hAX,hX,hg,hd,hm,hfg,hsys.and hw hread⟩

end Michael.Internal
