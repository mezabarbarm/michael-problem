module

public import Michael.Forcing.GroundRelativeLaverPredensityBank

/-!
# From the internal family and one hull to a valid choice

The generic name used to encode the family can be changed: the
projected row and the test for activity only see old labels of π.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


variable {τ σ c e d x X X₀ F₀ J₀ F J D a T E H n : M}
variable {ho : forcingOrder P R c} {hz : forcingOrder Q Z e}

theorem groundWordPicked.change_filter {G : Set M} {hg : GroundGeneric P R G}
    {v : hg.Extension ho.preorder} {I K : GroundName P}
    (h : groundWordPicked hg ho w L b B W σ Z τ J D U d x n E H I v)
    (hI : ∀ a, belongs (hg.embed ho a) (hg.interpret ho.preorder I) ↔ a ∈ G)
    (hK : ∀ a, belongs (hg.embed ho a) (hg.interpret ho.preorder K) ↔ a ∈ G) :
    groundWordPicked hg ho w L b B W σ Z τ J D U d x n E H K v := by
  obtain ⟨s,t,l,C,hs,ht,hn,⟨hD,hl,hb,hu,⟨a,ha,he⟩,hC,T,hT,hcov⟩,hf⟩ := h
  refine ⟨s,t,l,C,hs,ht,hn,⟨hD,hl,hb,hu,⟨a,ha,?_⟩,hC,T,hT,?_⟩,hf⟩
  · obtain ⟨_,a,_,_,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp ha
    exact (hK a).mpr ((hI a).mp he)
  · intro i hi V hv r k y hrk hkg hy
    obtain ⟨_,k,_,_,rfl⟩ := (hg.graph_embed_iff ho τ _ _).mp hrk
    exact hcov i hi V hv r _ y hrk ((hI k).mpr ((hK k).mp hkg)) hy

theorem groundWordBank.pick [Countable M]
    (h : groundWordBank P R c w L b B W σ Z τ J D d m π X₀ F₀ X T)
    (old : groundWordTables ho π S L w b B W X₀ F₀ J₀)
    (hπ : GroundProjection π S L P R)
    (hX : groundProduct X S Q) (hm : groundLaverCutoffs w d m)
    (hU : groundCSEval U) (hwU : isSubset w U) (hua : isSubset U A) (hT : belongs T U)
    (hcapt : ∀ f, belongs f U → groundWordCaptureAt P R c w X f U)
    (hsel : groundWordTailSelect ho w d m E A U H) (hn : belongs n w)
    (K : GroundName P) (hK : ∀ (G : Set M) (hg : GroundGeneric P R G) a,
      belongs (hg.embed ho a) (hg.interpret ho.preorder K) ↔ a ∈ G)
    (p : M) (_ : belongs p P) (hmaster : groundMasterOn P R U p)
    (x : M) (hx : belongs x U) (hxb : graphAt L x b)
    (v : GroundName P) (hv : graphAt F₀ x v.val)
    (G : Set M) (hg : GroundGeneric P R G) (hp : p ∈ G)
    (ha : ∃ a ∈ G, graphAt π x a) :
    groundWordPicked hg ho w L b B W σ Z τ J D U d x n E H K (hg.interpret ho.preorder v) := by
  obtain ⟨ht,i,hi,hif,hr⟩ := h
  let I : GroundName P := ⟨i,hi⟩
  have hI := GroundName.canonical_filter (I := I) hif ho G hg
  obtain ⟨z,hz,_⟩ := ht.entry ((old.dom x).mpr hxb)
  obtain ⟨v',a,N,Y,hv',hxa,hpair,hN,hY,hseq⟩ := hr x z hz
  obtain rfl : v' = v.val := old.graph.single hv' hv
  obtain ⟨a',hag,hxa'⟩ := ha
  obtain rfl := (show functionOn π S from ⟨P,hπ.graph⟩).single hxa' hxa
  let N' : GroundName P := ⟨N,hN⟩
  let Y' : GroundName P := ⟨Y,hY⟩
  have hseq' := (groundWordSequenceNames.force_iff (ho := ho) (I := I)
    (v := v) (N := N') (Y := Y')).mp hseq
  obtain ⟨hnu,hyu⟩ := hU.2 z N Y (hU.1 T x z hT hx hz X₀ ht) hpair
  exact (hseq'.pick hX hm hU hwU (hcapt N hnu) (hua Y hyu) hyu hsel hmaster hn hg hp
    ((hI _).mpr hag)).change_filter hI (hK G hg)

end Michael.Internal
