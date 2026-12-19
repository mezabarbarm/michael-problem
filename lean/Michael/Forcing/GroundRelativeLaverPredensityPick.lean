module

public import Michael.Forcing.GroundRelativeLaverPredensityCapture

/-!
# Taking a good cutoff, with both old labels in the same hull

The label pair is protected by the old master. Only the name of the
sequence of new lists enters the diagonal slalom selection; the lists
themselves need not belong to the old model.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


variable {τ σ c d x X F J D a E H g f n : M} {ho : forcingOrder P R c}

def groundWordTailSelect (ho : forcingOrder P R c) (w d m E A U H : M) : Prop :=
  ∀ q, groundMasterOn P R U q →
    ∀ Y : GroundName P, belongs Y.val A → belongs Y.val U →
      ∀ (G : Set M) (hG : GroundGeneric P R G), q ∈ G →
        groundCSLists (hG.embed ho w) (hG.embed ho d) (hG.interpret ho.preorder Y) →
        ∀ n, belongs n w → ∃ k l T, belongs k w ∧ belongs n k ∧
          graphAt m k l ∧ belongs n l ∧
          graphAt (hG.interpret ho.preorder Y) (hG.embed ho k) T ∧
          ∀ i, belongs i w → ¬ belongs i l → ∀ V Z K,
            graphAt E i V → graphAt T (hG.embed ho i) Z → graphAt H i K →
            ∀ y, belongs y (hG.embed ho V) → belongs y Z → belongs y (hG.embed ho K)

theorem groundSlalom.word_select (hw : omegaSet w)
    (hf : groundWidth w f) (hg : groundWidth w g)
    (hfg : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (hu : embeds U w) (hinit : groundSlalom w g D) :
    ∃ H, groundSlalom w f H ∧
      (∀ i X Y, graphAt D i X → graphAt H i Y → isSubset X Y) ∧
      ∀ P R t (ho : forcingOrder P R t) d m E A,
        groundWidth w d → groundLaverCutoffs w d m → groundCSRead ho w g d E A U →
        groundWordTailSelect ho w d m E A U H :=
  groundSlalom.cs_family_select hw hf hg hfg hu hinit

theorem groundWordSequenceNames.pick [Countable M] {I v N Y : GroundName P}
    (h : groundWordSequenceNames ho w L b B W σ Z τ J D d x m a X I v N Y)
    (hX : groundProduct X S Q) (hm : groundLaverCutoffs w d m)
    (hU : groundCSEval U) (hwU : isSubset w U)
    (hN : groundWordCaptureAt P R c w X N.val U) (hY : belongs Y.val A) (hYu : belongs Y.val U)
    (hsel : groundWordTailSelect ho w d m E A U H)
    (hmaster : groundMasterOn P R U p) (hn : belongs n w)
    {G : Set M} (hg : GroundGeneric P R G) (hp : p ∈ G)
    (ha : belongs (hg.embed ho a) (hg.interpret ho.preorder I)) :
    groundWordPicked hg ho w L b B W σ Z τ J D U d x n E H I (hg.interpret ho.preorder v) := by
  let _ := hg.zfc ho
  have he := h G hg
  obtain ⟨k,l,T,hk,_,hkl,hnl,hT,htail⟩ := hsel p hmaster Y hY hYu G hg hp (he.lists ha) n hn
  obtain ⟨z,hz,hkz,_⟩ := he.1.2 _ ((hg.embed_mem ho k w).mpr hk)
  have hzU := hN.value h.pair_function hmaster hg hp hk (hwU k hk) hkz
  obtain ⟨z,hzX,rfl⟩ := (hg.belongs_embed_iff ho z X).mp hz
  obtain ⟨s,_,t,_,hst⟩ := (hX z).mp hzX
  obtain ⟨hsU,htU⟩ := hU.2 z s t ((hg.embed_mem ho z U).mp hzU) hst
  obtain ⟨l',s',t',hkl',hst',hc⟩ := he.2.2 _ _ _ hkz hT ha
  obtain rfl := (hg.embed_function ho hm.1).single ((hg.embed_mem ho k w).mpr hk) hkl'
    ((hg.embed_graph ho m k l).mpr hkl)
  obtain ⟨rfl,rfl⟩ := hst'.inj ((hg.embed_pair ho z s t).mpr hst)
  exact ⟨s,t,l,T,hsU,htU,hnl,hc,htail⟩

end Michael.Internal
