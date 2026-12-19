module

public import Michael.Forcing.GroundPrefixWordFamily
public import Michael.Forcing.GroundRelativeLaverPredensityBank

/-!
# Internal choices for all pairs of strict prefixes

The family F is selected once at every cut. A second internal map
G(i)(j) contains names for all the possible old labels and for all
cutoffs. It is selected before any hull, master or final slalom.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {k : ℕ}
variable {T C w S L b B W d m F i j V Y Y' P R π γ κ K : M}

set_option maxHeartbeats 1500000

def groundPrefixIntervals (T C w γ : M) : Prop :=
  ∀ i j, belongs i j → belongs j γ →
    ∀ P R c, groundLayer T C w i P R → groundBlank c i →
      ∀ (ho : forcingOrder P R c) Q Z τ, groundLayer T C w j Q Z →
        groundHistoryProjection τ Q P i →
        ∀ (G : Set M) (hg : GroundGeneric P R G) Q' Z',
          GroundFactor hg ho τ Q Z Q' Z' → groundLaver Q' Z' (hg.embed ho w)

def groundPrefixBankAt (T C w S L b B W d m F i j V : M) : Prop :=
  ∃ Y Y' P R c π A N Q Z σ τ X, graphAt F i Y ∧ graphAt F j Y' ∧
    groundLayer T C w i P R ∧ groundBlank c i ∧ forcingOrder P R c ∧
    groundHistoryProjection π S P i ∧ groundPrefixWords P R c π w L b B W A N Y ∧
    groundLayer T C w j Q Z ∧ groundHistoryProjection σ S Q j ∧
    groundHistoryProjection τ Q P i ∧ groundProduct X S Q ∧
    groundWordBank P R c w L b B W σ Z τ Y' S d m π A N X V

def groundPrefixBankAtF (T C w S L b B W d m F i j V : Fin k) : Code k := groundReindex
  (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (graphAtF 10 11 14 ⊓
    (graphAtF 10 12 15 ⊓
    (groundLayerF 0 1 2 11 16 17 ⊓
    (groundBlankF 18 11 ⊓
    (forcingOrderF 16 17 18 ⊓
    (groundHistoryProjectionF 19 3 16 11 ⊓
    (groundPrefixWordsF 16 17 18 19 2 4 5 6 7 20 21 14 ⊓
    (groundLayerF 0 1 2 12 22 23 ⊓
    (groundHistoryProjectionF 24 3 22 12 ⊓
    (groundHistoryProjectionF 25 22 16 11 ⊓
    (groundProductF 26 3 22 ⊓
    groundWordBankF 16 17 18 2 4 5 6 7 24 23 25 15 3 8 9 19 20 21 26 13))))))))))))))))))))))))
  ![T,C,w,S,L,b,B,W,d,m,F,i,j,V]

theorem realize_groundPrefixBankAt (T C w S L b B W d m F i j V : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundPrefixBankAtF T C w S L b B W d m F i j V).Realize e u ↔
      groundPrefixBankAt (u T) (u C) (u w) (u S) (u L) (u b) (u B) (u W) (u d) (u m)
        (u F) (u i) (u j) (u V) := by
  simp only [groundPrefixBankAtF,groundPrefixBankAt,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_groundLayer,
    realize_groundBlank,realize_forcingOrder,realize_groundHistoryProjection,realize_groundPrefixWords,
    realize_groundProduct,realize_groundWordBank]
  rfl

def groundPrefixBanks (T C w γ S L b B W d m F G : M) : Prop :=
  functionOn G γ ∧ ∀ i D, graphAt G i D → functionOn D γ ∧
    ∀ j V, graphAt D j V → belongs i j → groundPrefixBankAt T C w S L b B W d m F i j V

variable [Countable M]

theorem groundPrefixIntervals.bank_at (h : groundPrefixIntervals T C w γ)
    (hw : omegaSet w) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hc : groundAlphabet κ K C) (hr : groundRules T κ C w)
    (hS : groundLayer T C w γ S L) (hl : preorderOn S L)
    (hd : groundWidth w d) (hm : groundLaverCutoffs w d m)
    (hF : functionOn F γ) (hf : ∀ i Y, graphAt F i Y → groundPrefixAt T C w S L b B W i Y)
    (hij : belongs i j) (hj : belongs j γ) :
    ∃ V, groundPrefixBankAt T C w S L b B W d m F i j V := by
  have hi := hγ.1 j hj i hij
  obtain ⟨Y,hY,_⟩ := hF.entry hi
  obtain ⟨Y',hY',_⟩ := hF.entry hj
  obtain ⟨P,R,c,π,A,N,hP,hc',ho,hπ,hwords⟩ := hf i Y hY
  obtain ⟨Q,Z,e,σ,A',N',hQ,_,hz,hσ,hwords'⟩ := hf j Y' hY'
  have hij' := (hγ.member hj).1 i hij
  obtain ⟨τ,hτ,_⟩ := ground_history_projection hQ.1 hP.1 hij'
  have hπ' := hπ.projection hw hc hr hγκ (hγ.1 i hi) (hγ.member hi).1 hS.1 hP.1 hS.2 hP.2
  have hσ' := hσ.projection hw hc hr hγκ (hγ.1 j hj) (hγ.member hj).1 hS.1 hQ.1 hS.2 hQ.2
  have hjκ : isSubset j κ := fun z he => hγκ z (hγ.1 j hj z he)
  have hτ' := hτ.projection hw hc hr hjκ hij' (hγ.member hi).1 hQ.1 hP.1 hQ.2 hP.2
  have comp : ∀ x u a, graphAt σ x u → graphAt π x a → graphAt τ u a := by
    intro x u a hu ha
    have hx := (show functionOn σ S from ⟨Q,hσ.1⟩).domain hu
    obtain ⟨a',_,ha',_⟩ := hτ.1.2 _ (hσ.1.value hx hu)
    obtain rfl := hπ.1.single hx ha (hπ.compose_at hS.1 hσ hτ hu ha')
    exact ha'
  have old := (groundPrefixWords.iff ho hπ' hl).mp hwords
  have family := (groundPrefixWords.iff hz hσ' hl).mp hwords'
  obtain ⟨X,hX,_⟩ := ground_product S Q
  have hD : groundDense S L S := ⟨fun _ ht => ht,fun x hx => ⟨x,hx,hl.1 x hx⟩⟩
  obtain ⟨V,hV⟩ := old.bank family hπ' hσ' hτ' comp hl
    (h i j hij hj P R c hP hc' ho Q Z τ hQ hτ) hX hd hm hD
  exact ⟨V,Y,Y',P,R,c,π,A,N,Q,Z,σ,τ,X,hY,hY',hP,hc',ho,hπ,hwords,hQ,hσ,hτ,hX,hV⟩

theorem groundPrefixIntervals.banks (h : groundPrefixIntervals T C w γ)
    (hw : omegaSet w) (hγ : ordinalSet γ) (hγκ : isSubset γ κ)
    (hc : groundAlphabet κ K C) (hr : groundRules T κ C w)
    (hS : groundLayer T C w γ S L) (hl : preorderOn S L)
    (hd : groundWidth w d) (hm : groundLaverCutoffs w d m)
    (hF : functionOn F γ) (hf : ∀ i Y, graphAt F i Y → groundPrefixAt T C w S L b B W i Y) :
    ∃ G, groundPrefixBanks T C w γ S L b B W d m F G := by
  let φ : Code 14 := functionOnF 13 3 ⊓
    allQ (allQ (impQ (graphAtF 13 14 15) (impQ (belongsF 12 14)
      (groundPrefixBankAtF 0 1 2 4 5 6 7 8 9 10 11 12 14 15))))
  let v : Fin 12 → M := ![T,C,w,γ,S,L,b,B,W,d,m,F]
  have eq (i D : M) : φ.Realize default (Fin.snoc (Fin.snoc v i) D) ↔ functionOn D γ ∧
      ∀ j V, graphAt D j V → belongs i j → groundPrefixBankAt T C w S L b B W d m F i j V := by
    simp only [φ,v,BoundedFormula.realize_inf,realize_functionOn,allQ,impQ,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,realize_graphAt,realize_belongs,realize_groundPrefixBankAt]
    rfl
  obtain ⟨G,hG,hout⟩ := ground_uniformize γ φ v (by
    intro i _
    let ψ : Code 14 := impQ (belongsF 11 12) (groundPrefixBankAtF 0 1 2 3 4 5 6 7 8 9 10 11 12 13)
    let u : Fin 12 → M := ![T,C,w,S,L,b,B,W,d,m,F,i]
    have eq' (j V : M) : ψ.Realize default (Fin.snoc (Fin.snoc u j) V) ↔
        (belongs i j → groundPrefixBankAt T C w S L b B W d m F i j V) := by
      simp only [ψ,u,impQ,BoundedFormula.realize_imp,realize_belongs,realize_groundPrefixBankAt]
      rfl
    obtain ⟨D,hD,hin⟩ := ground_uniformize γ ψ u (by
      intro j hj
      by_cases hij : belongs i j
      · obtain ⟨V,hV⟩ := h.bank_at hw hγ hγκ hc hr hS hl hd hm hF hf hij hj
        exact ⟨V,(eq' j V).mpr (fun _ => hV)⟩
      · exact ⟨i,(eq' j i).mpr (fun h' => (hij h').elim)⟩)
    exact ⟨D,(eq i D).mpr ⟨hD,fun j V hv => (eq' j V).mp (hin j V hv)⟩⟩)
  exact ⟨G,hG,fun i D hD => (eq i D).mp (hout i D hD)⟩

end Michael.Internal

