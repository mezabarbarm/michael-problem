module

public import Michael.Forcing.GroundRelativeLaverPredensityNames
public import Michael.Forcing.GroundFunctionDecisions

/-!
# The old decision table of a quotient interpretation

A prefix decision for a letter of the word has a witness in the full
table extending the base label, with compatible projection. Hence the
prefix alphabets are subalphabets of the original finite rows.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {t x a D F i y d T : M} {ho : forcingOrder P R t}
variable {N : GroundName P}

theorem groundWordNames.forced [Countable M]
    (h : groundWordNames ho π S L w b B W D F)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L)
    (hxa : graphAt π x a) (hN : graphAt F x N.val) :
    ho.forcesFunction a N w B := by
  have ha := hπ.graph.value ((show functionOn π S from ⟨P,hπ.graph⟩).domain hxa) hxa
  let v : Fin 3 → GroundName P := ![N,ho.check w,ho.check B]
  have e : Subtype.val ∘ v = ![N.val,(ho.check w).val,(ho.check B).val] := by
    funext i; fin_cases i <;> rfl
  unfold forcingOrder.forcesFunction
  rw [← e]
  apply (groundForces_iff_generics ho.preorder ha _ v).mpr
  intro G hg hag
  obtain ⟨Q',Z',f⟩ := hπ.factor hl hg ho
  exact (realize_functionGraph _ _ _ _ _).mpr (h.read x a hxa N hN G hg hag _ _ f).1

theorem groundWordNames.reflect [Countable M]
    (h : groundWordNames ho π S L w b B W D F)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L)
    (hw : omegaSet w) (hxa : graphAt π x a) (hN : graphAt F x N.val)
    (hi : belongs i w) (hda : graphAt R d a) (hy : ho.decidesValue d N i y) :
    ∃ r c, graphAt L r x ∧ graphAt π r c ∧ groundCompatible R d c ∧
      groundDecision L b B W i r y := by
  obtain ⟨G,hdg,hg⟩ := exists_groundGeneric ho.preorder (ho.preorder.2.1 _ _ hda).1
  obtain ⟨Q',Z',f⟩ := hπ.factor hl hg ho
  have hv := h.read x a hxa N hN G hg (hg.upward hdg hda) _ _ f
  have hiy := (hg.value_iff ho N i y).mpr ⟨d,hdg,hy⟩
  obtain ⟨r,c,z,hrx,hrc,hcg,hiz,hrz⟩ := f.word_letter hw hi hv
  let _ := hg.zfc ho
  obtain rfl := hg.embed_injective ho (hv.1.single ((hg.embed_mem ho i w).mpr hi) hiy hiz)
  obtain ⟨e,_,hed,hec⟩ := hg.directed hdg hcg
  exact ⟨r,c,hrx,hrc,⟨e,hed,hec⟩,hrz⟩

theorem groundWordNames.table [Countable M] (h : groundWordNames ho π S L w b B W D F)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L)
    (hw : omegaSet w) (hfin : groundFiniteRows L b w B W)
    (hxa : graphAt π x a) (hN : graphAt F x N.val) :
    ∃ T, groundDecisionTable R a w B T ∧ groundFiniteRows R a w B T ∧
      (∀ i, belongs i w → ∀ d y, groundDecision R a B T i d y →
        ∃ r c, graphAt L r x ∧ graphAt π r c ∧ groundCompatible R d c ∧
          groundDecision L b B W i r y) ∧
      ∀ d, belongs d P → ∀ i, belongs i w → ∀ y, belongs y B →
        (atomLookup T d i y ↔ ho.decidesValue d N i y) := by
  obtain ⟨T,hT,he⟩ := (h.forced hπ hl hxa hN).table
  have hc : ∀ i, belongs i w → ∀ d y, groundDecision R a B T i d y →
      ∃ r c, graphAt L r x ∧ graphAt π r c ∧ groundCompatible R d c ∧
        groundDecision L b B W i r y := by
    rintro i hi d y ⟨hda,hy,hdy⟩
    exact h.reflect hπ hl hw hxa hN hi hda
      ((he d (ho.preorder.2.1 _ _ hda).1 i hi y hy).mp hdy)
  refine ⟨T,hT,?_,hc,he⟩
  intro i hi E hE
  obtain ⟨A,hA,_⟩ := ground_possibilities L b B W i
  apply (hfin i hi A hA).of_subset
  intro y hy
  obtain ⟨d,hd⟩ := (hE y).mp hy
  obtain ⟨r,_,_,_,_,hr⟩ := hc i hi d y hd
  exact (hA y).mpr ⟨r,hr⟩

end Michael.Internal
