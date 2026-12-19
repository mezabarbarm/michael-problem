module

public import Michael.Model.GroundDiagramVertices

/-!
# One-step links on a diagram of projected orders

The lists used for the old and new readings come from a single slalom.
Every step uses a bank chosen before the countable hull. The conclusion
retains the exact projection of the new prefix and the comparison of
the labels read in the two threads.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w U S L b B W H n P R π Y p V J A D E F g d m O Q Z σ Y' : M}

def groundDiagramBlock (w U S L b B W O g d m P R π Y Q Z σ Y' : M) : Prop :=
  ∃ τ c e X₀ X N₀ N X' T M₀, ∃ ho : forcingOrder P R c, ∃ hz : forcingOrder Q Z e,
    GroundProjection π S L P R ∧ GroundProjection σ S L Q Z ∧
    GroundProjection τ Q Z P R ∧
    (∀ x u a, graphAt σ x u → graphAt τ u a → graphAt π x a) ∧
    groundLocalAdvance P R Q Z τ U ∧ groundWordTables ho π S L w b B W X₀ N₀ Y ∧
    groundWordTables hz σ S L w b B W X N Y' ∧ groundProduct X' S Q ∧
    transitiveSet M₀ ∧ belongs T M₀ ∧ belongs T U ∧
    groundWordBank P R c w L b B W σ Z τ Y' S d m π X₀ N₀ X' T ∧
    (∀ z, belongs z U → groundWordCaptureAt P R c w X' z U) ∧ groundCSRead ho w g d O M₀ U

variable [Countable M]

theorem groundDiagramBlock.advance
    (h : groundDiagramBlock w U S L b B W O g d m P R π Y Q Z σ Y')
    (hw : omegaSet w) (hl : preorderOn S L) (ht : groundDecisionTable L b w B W)
    (hO : functionOn O w) (he : ∀ i V, graphAt O i V → groundPossibilities L b B W i V)
    (hm : groundLaverCutoffs w d m) (hU : groundCSEval U) (hwU : isSubset w U)
    (hh : functionOn H w)
    (hsel : ∀ P R c (ho : forcingOrder P R c) A, groundCSRead ho w g d O A U →
      groundWordTailSelect ho w d m O A U H)
    {l : M} (hlw : belongs l w) (hs : groundDiagramState w U S L b B W H n P R π Y p V) :
    ∃ q V' τ, groundDiagramState w U S L b B W H l Q Z σ Y' q V' ∧ graphAt τ q p ∧
      GroundProjection τ Q Z P R ∧
      (∀ x u a, graphAt σ x u → graphAt τ u a → graphAt π x a) ∧
      ∀ a y c, graphAt Z a q → graphAt V' a y → graphAt τ a c →
        ∃ x, graphAt V c x ∧ graphAt L y x := by
  obtain ⟨τ,c,e,X₀,X,N₀,N,X',T,M₀,ho,hz,hπ,hσ,hτ,hcomp,hadv,old,family,hX',
    hM,hTM,hT,hbank,hcapt,hcs⟩ := h
  obtain ⟨K,hK,_⟩ := hh.entry hlw
  obtain ⟨I,hp,hmast,_,hi,hpre,hv,hfit,_⟩ := hs
  obtain ⟨q,Y'',V',hqp,hq,hys,hyu,hpre',ht',hrow,hfit',hlink⟩ :=
    old.advance_orders family hw hl ht hO he hπ hσ hτ hadv hp hmast hv hpre
      (fun _ _ _ hv' => hi _ (hv.entry hv').2) hfit hlw hK (fun _ h => h)
      hbank hX' hm hU hwU hM hTM hT hcapt (hsel _ _ _ ho M₀ hcs)
  refine ⟨q,V',τ,⟨Y'',(show functionOn τ Q from ⟨P,hτ.graph⟩).domain hqp,hq,hys,hyu,
    hpre',ht',hfit',?_⟩,hqp,hτ,hcomp,hlink⟩
  intro K' hK' a x hx
  obtain rfl := hh.single hK hK'
  exact hrow x (ht'.entry hx).2

def groundDiagramBlocks (w U S L b B W O g d m A D E F : M) : Prop :=
  ∀ n l, belongs n w → isSuccessor n l → ∀ P R π Y Q Z σ Y',
    graphAt A n P → graphAt D n R → graphAt E n π → graphAt F n Y →
    graphAt A l Q → graphAt D l Z → graphAt E l σ → graphAt F l Y' →
    groundDiagramBlock w U S L b B W O g d m P R π Y Q Z σ Y'

theorem groundDiagramBlocks.transitions
    (h : groundDiagramBlocks w U S L b B W O g d m A D E F)
    (hw : omegaSet w) (hl : preorderOn S L) (ht : groundDecisionTable L b w B W)
    (hO : functionOn O w) (he : ∀ i V, graphAt O i V → groundPossibilities L b B W i V)
    (hm : groundLaverCutoffs w d m) (hU : groundCSEval U) (hwU : isSubset w U)
    (hj : functionOn J w) (ha : functionOn A w) (hd : functionOn D w)
    (he' : functionOn E w) (hf : functionOn F w) (hh : functionOn H w)
    (hsel : ∀ P R c (ho : forcingOrder P R c) A, groundCSRead ho w g d O A U →
      groundWordTailSelect ho w d m O A U H) :
    groundDiagramTransitions w U S L b B W H J A D E F := by
  intro n i p V hn hs l hnl
  obtain ⟨l',hlw,hll⟩ := hw.1.2 _ hn
  obtain rfl := hll.unique hnl
  obtain ⟨P,R,π,Y,_,hP,hR,hπ,hY,hst⟩ := hs
  obtain ⟨j,hj',_⟩ := hj.entry hlw
  obtain ⟨Q,hQ,_⟩ := ha.entry hlw
  obtain ⟨Z,hZ,_⟩ := hd.entry hlw
  obtain ⟨σ,hσ,_⟩ := he'.entry hlw
  obtain ⟨Y',hY',_⟩ := hf.entry hlw
  have hblock := h n _ hn hnl P R π Y Q Z σ Y' hP hR hπ hY hQ hZ hσ hY'
  obtain ⟨q,V',τ,hst',hqp,hτ,hcomp,hlink⟩ :=
    hblock.advance hw hl ht hO he hm hU hwU hh hsel hlw hst
  refine ⟨j,q,V',τ,⟨Q,Z,σ,Y',hj',hQ,hZ,hσ,hY',hst'⟩,hqp,?_,?_,?_⟩
  · intro Q' Z' P' R' hQ' hZ' hP' hR'
    obtain rfl := ha.single hQ hQ'
    obtain rfl := hd.single hZ hZ'
    obtain rfl := ha.single hP hP'
    obtain rfl := hd.single hR hR'
    exact hτ
  · intro π' σ' hπ' hσ'
    obtain rfl := he'.single hπ hπ'
    obtain rfl := he'.single hσ hσ'
    exact hcomp
  · intro R' Z' hR' hZ'
    obtain rfl := hd.single hR hR'
    obtain rfl := hd.single hZ hZ'
    exact hlink

end Michael.Internal
