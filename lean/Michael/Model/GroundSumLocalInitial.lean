module

public import Michael.Model.GroundSumLocalBlocks
public import Michael.Forcing.GroundCSLaverCommon

/-!
# The initial reading at the empty cut

There is just one possible history at zero in an arbitrary model of
ZFC. Thus the table of an interpretation of b gives one old word,
chosen before the common slalom. A thread with the sole label b is
safe for every slalom containing this word. We never assume that
b decides any letter in the full order.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w U γ S L J H F f b B W E d n m i j p q v v' D Y Y' K κ : M}
variable {e P R t π A N g : M} {ho : forcingOrder P R t}

theorem groundWordTables.initial (old : groundWordTables ho π S L w b B W A N Y)
    (he : isEmptySet e) (hP : groundLayer T C w e P R)
    (hπ : groundHistoryProjection π S P e) (hl : preorderOn S L) (hb : belongs b S) :
    ∃ u V, functionOn u w ∧ ∀ U H, belongs e U → belongs b U →
      (∀ i x D, graphAt u i x → graphAt H i D → belongs x D) →
      groundLaverSafe T C w U S B H Y e e V := by
  have hempty : ∀ a, belongs a P → a = e := by
    intro a ha
    obtain ⟨_,hf⟩ := ((hP.1 a).mp ha).1.1
    apply isEmptySet.unique _ he
    intro z hz
    obtain ⟨x,hx,_⟩ := hf.1 z hz
    exact he x hx
  obtain ⟨a,ha,hba,_⟩ := hπ.1.2 b hb
  obtain rfl := (hempty a ha).symm
  have hre := ho.preorder.1 e ha
  have hr : ∀ r, graphAt R r e → r = e :=
    fun r h => hempty r (ho.preorder.2.1 _ _ h).1
  obtain ⟨Q,hQ,_⟩ := old.tables.entry ((old.dom b).mpr (hl.1 b hb))
  have hdec := (old.finite b e Q hba hQ).1
  obtain ⟨u,hu,hval⟩ := ground_uniformize w
    (exQ (groundDecisionF 0 1 2 3 4 6 5)) ![R,e,B,Q] (by
      intro i hi
      obtain ⟨r,y,_,hy⟩ := (hdec i hi).2 e hre
      simp only [exQ,BoundedFormula.realize_ex,realize_groundDecision]
      exact ⟨y,r,hy⟩)
  simp only [exQ,BoundedFormula.realize_ex,realize_groundDecision] at hval
  have hv : ∀ i y, graphAt u i y → ∃ r, groundDecision R e B Q i r y := hval
  obtain ⟨X,hX'⟩ := doubleton_exists b b
  have hX := singleton_iff.mpr hX'
  have hXS : isSubset X S := fun y hy => ((hX y).mp hy).symm ▸ hb
  obtain ⟨V,hV⟩ := ground_thread ho.preorder hπ.1 hXS
  refine ⟨u,V,hu,?_⟩
  intro U H heu hbu hc
  refine ⟨P,R,π,X,hP,hπ,ha,?_,hXS,?_,hV,?_⟩
  · intro D _ hd r h
    obtain ⟨a,had,har⟩ := hd.2 r (ho.preorder.2.1 _ _ h).1
    obtain rfl := (hempty a (hd.1 _ had)).symm
    exact ⟨e,heu,had,e,har,hre⟩
  · intro a hat
    obtain rfl := (hr a hat).symm
    exact ⟨b,(hX b).mpr rfl,e,hba,e,hre,hre⟩
  · intro a x hat hx
    obtain rfl := (hr a hat).symm
    obtain rfl := (hX x).mp (hV.entry hx).2
    refine ⟨hbu,Q,hQ,?_⟩
    intro i hi D hD r y hdy
    obtain ⟨z,hz,_⟩ := hu.entry hi
    obtain ⟨s,hs⟩ := hv i z hz
    obtain rfl := (hr r hdy.1).symm
    obtain rfl := (hr s hs.1).symm
    obtain rfl := (hdec i hi).1 _ _ _ _ hdy hs ⟨e,hre,hre⟩
    exact hc i y D hz hD

/-- The envelope can be selected after taking the initial old word,
yet before considering any master or generic of the remaining cuts. -/
theorem groundWordTables.start (old : groundWordTables ho π S L w b B W A N Y)
    (he : isEmptySet e) (hP : groundLayer T C w e P R)
    (hπ : groundHistoryProjection π S P e) (hl : preorderOn S L) (hb : belongs b S)
    (hw : omegaSet w) (hwu : isSubset w U) (hbu : belongs b U) (hu : embeds U w)
    (hf : groundWidth w f) (hg : groundWidth w g)
    (hfg : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a) :
    ∃ H V, groundSlalom w f H ∧ groundLaverSafe T C w U S B H Y e e V ∧
      ∀ P R t (ord : forcingOrder P R t) d m E A,
        groundWidth w d → groundLaverCutoffs w d m → groundCSRead ord w g d E A U →
        ∀ q, groundMasterOn P R U q →
          ∀ X : GroundName P, belongs X.val A → belongs X.val U →
            ∀ (G : Set M) (hG : GroundGeneric P R G), q ∈ G →
              groundCSLists (hG.embed ord w) (hG.embed ord d) (hG.interpret ord.preorder X) →
              ∀ n, belongs n w → ∃ k l T, belongs k w ∧ belongs n k ∧
                graphAt m k l ∧ belongs n l ∧
                graphAt (hG.interpret ord.preorder X) (hG.embed ord k) T ∧
                ∀ i, belongs i w → ¬ belongs i l → ∀ V Z K,
                  graphAt E i V → graphAt T (hG.embed ord i) Z → graphAt H i K →
                  ∀ y, belongs y (hG.embed ord V) → belongs y Z → belongs y (hG.embed ord K) := by
  obtain ⟨e',he',hee⟩ := hw.1.1
  obtain rfl := he.unique hee
  obtain ⟨u,V,huw,hinit⟩ := old.initial he hP hπ hl hb
  obtain ⟨X,hX,hux⟩ := hg.singleton_rows huw
  obtain ⟨H,hH,hXH,hsel⟩ := groundSlalom.cs_family_select hw hf hg hfg hu hX
  refine ⟨H,V,hH,hinit U H (hwu e he') hbu ?_,hsel⟩
  intro i x D hx hD
  obtain ⟨Z,hZ,_⟩ := hX.1.entry (huw.domain hx)
  exact hXH i Z D hZ hD x (hux i x Z hx hZ)

end Michael.Internal
