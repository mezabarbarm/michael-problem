module

public import Michael.Forcing.GroundPrefixWords
public import Michael.Forcing.GroundClimb

/-!
# Internal choice of interpretations at every strict prefix

The selected object at a cut is the family of decision tables. The top
used to form its names is always the empty-support history of that cut.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {k : ℕ}
variable {T C w S L b B W i Y P R π γ κ K : M}

def groundPrefixAt (T C w S L b B W i Y : M) : Prop :=
  ∃ P R t π A N, groundLayer T C w i P R ∧ groundBlank t i ∧ forcingOrder P R t ∧
    groundHistoryProjection π S P i ∧ groundPrefixWords P R t π w L b B W A N Y

def groundPrefixAtF (T C w S L b B W i Y : Fin k) : Code k := groundReindex
  (exQ (exQ (exQ (exQ (exQ (exQ (groundLayerF 0 1 2 8 10 11 ⊓ (groundBlankF 12 8 ⊓
    (forcingOrderF 10 11 12 ⊓ (groundHistoryProjectionF 13 3 10 8 ⊓
      groundPrefixWordsF 10 11 12 13 2 4 5 6 7 14 15 9))))))))))
  ![T,C,w,S,L,b,B,W,i,Y]

theorem realize_groundPrefixAt (T C w S L b B W i Y : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundPrefixAtF T C w S L b B W i Y).Realize e u ↔
      groundPrefixAt (u T) (u C) (u w) (u S) (u L) (u b) (u B) (u W) (u i) (u Y) := by
  simp only [groundPrefixAtF,groundPrefixAt,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_groundLayer,realize_groundBlank,
    realize_forcingOrder,realize_groundHistoryProjection,realize_groundPrefixWords]
  rfl

variable [M ⊨ ZFC.theory] [Countable M]

set_option maxHeartbeats 900000

theorem groundDecisionTable.prefix_family
    (ht : groundDecisionTable L b w B W) (hf : groundFiniteRows L b w B W)
    (hw : omegaSet w) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hc : groundAlphabet κ K C) (hr : groundRules T κ C w)
    (hS : groundLayer T C w γ S L) (hl : preorderOn S L) :
    ∃ F, functionOn F γ ∧ ∀ i Y, graphAt F i Y → groundPrefixAt T C w S L b B W i Y := by
  let φ : Code 10 := groundPrefixAtF 0 1 2 3 4 5 6 7 8 9
  let v : Fin 8 → M := ![T,C,w,S,L,b,B,W]
  have eq (i Y : M) : φ.Realize default (Fin.snoc (Fin.snoc v i) Y) ↔
      groundPrefixAt T C w S L b B W i Y := realize_groundPrefixAt _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨F,hF,he⟩ := ground_uniformize γ φ v (by
    intro i hi
    have hiκ : isSubset i κ := fun z hz => hγκ z (hγ.1 i hi z hz)
    obtain ⟨P,R,t,hP,hR,hb,ho⟩ := hr.order hc hiκ (hγ.member hi).1
    obtain ⟨π,hπ,_⟩ := ground_history_projection hS.1 hP (hγ.1 i hi)
    have hp := hπ.projection hw hc hr hγκ (hγ.1 i hi) (hγ.member hi).1 hS.1 hP hS.2 hR
    obtain ⟨A,N,hn⟩ := ht.word_names hp hl ho hw
    obtain ⟨Y,hy⟩ := hn.internal_tables hp hl hw hf
    exact ⟨Y,(eq i Y).mpr ⟨P,R,t,π,A,N,⟨hP,hR⟩,hb,ho,hπ,(groundPrefixWords.iff ho hp hl).mpr hy⟩⟩)
  exact ⟨F,hF,fun i Y h => (eq i Y).mp (he i Y h)⟩

theorem groundPrefixAt.tables (hp : groundPrefixAt T C w S L b B W i Y)
    (hw : omegaSet w) (hγ : ordinalSet γ) (hγκ : isSubset γ κ) (hi : belongs i γ)
    (hc : groundAlphabet κ K C) (hr : groundRules T κ C w)
    (hS : groundLayer T C w γ S L) (hl : preorderOn S L)
    (hP : groundLayer T C w i P R) (hπ : groundHistoryProjection π S P i) :
    ∃ t A N, ∃ ho : forcingOrder P R t, groundBlank t i ∧ groundWordTables ho π S L w b B W A N Y := by
  obtain ⟨P',R',t,π',A,N,hP',hb,ho,hπ',hy⟩ := hp
  obtain ⟨rfl,rfl⟩ := hP.unique hP'
  obtain ⟨_,_,he⟩ := ground_history_projection hS.1 hP.1 (hγ.1 i hi)
  obtain rfl := (he π hπ).trans (he π' hπ').symm
  have hp' := hπ'.projection hw hc hr hγκ (hγ.1 i hi) (hγ.member hi).1 hS.1 hP.1 hS.2 hP.2
  exact ⟨t,A,N,ho,hb,(groundPrefixWords.iff ho hp' hl).mp hy⟩

end Michael.Internal
