module

public import Michael.Forcing.GroundCSLaverChoice

/-!
# Reusing the same hull across prefixes

The two parameters K (composed name transformation) and T (test table)
are chosen before the hull. Every hull closed under evaluation and
ordered-pair decomposition containing both has the indicated transfer
property for *every* master of that hull. Hence using one master does
not require choosing a fresh hull at each stage. No existence of a
coherent sequence of masters is asserted here.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u

variable {M : Type u} [language.Structure M]
variable {w f g h d m U A S B E D p q P R t H X T K I : M}

def groundCSEval (U : M) : Prop :=
  (∀ f a b, belongs f U → belongs a U → graphAt f a b → ∀ D, functionOn f D → belongs b U) ∧
    ∀ z x y, belongs z U → pairCode z x y → belongs x U ∧ belongs y U

variable [M ⊨ ZFC.theory]

theorem groundClosedSets.cs_eval (hw : omegaSet w) (hX : transitiveSet X) :
    groundClosedSets w X groundCSEval := by
  apply ((groundClosedSets.transitive_eval hw hX).and hw (groundClosedSets.unpair hw X)).imp
  rintro U hu _ ⟨hev,hp⟩
  refine ⟨hev,?_⟩
  intro z x y hz hxy
  obtain ⟨hx,hy⟩ := hX.pair_entries (hu z hz) hxy
  exact hp z hz x y hx hy hxy

theorem groundClosedSets.cs_lookup (hw : omegaSet w) (hX : transitiveSet X)
    (hT : belongs T X) (hK : belongs K X) (hTf : functionOn T I) (hKf : functionOn K I) :
    groundClosedSets w X (fun U => groundCSEval U ∧
      ∀ i, belongs i U → ∀ s r, graphAt T i s → graphAt K i r → belongs s U ∧ belongs r U) := by
  apply ((groundClosedSets.cs_eval hw hX).and hw
    ((groundClosedSets.constant hw hT).and hw (groundClosedSets.constant hw hK))).imp
  rintro U _ _ ⟨hev,ht,hk⟩
  exact ⟨hev,fun i hi s r hs hr =>
    ⟨hev.1 T i s (ht i hi) hi hs I hTf,hev.1 K i r (hk i hi) hi hr I hKf⟩⟩

def groundCSRead (ho : forcingOrder P R t) (w g d E A U : M) : Prop :=
  ∀ q, groundMasterOn P R U q → ∀ Y : GroundName P, belongs Y.val A → belongs Y.val U →
    ∀ (G : Set M) (hG : GroundGeneric P R G), q ∈ G →
      groundCSLists (hG.embed ho w) (hG.embed ho d) (hG.interpret ho.preorder Y) →
      ∃ L, belongs L U ∧ groundSlalom w g L ∧ ∀ i b, belongs i w → graphAt d i b →
        ∀ k, belongs k b → ∀ W, graphAt (hG.interpret ho.preorder Y) (hG.embed ho k) W →
          ∀ V Z Q, graphAt E i V → graphAt W (hG.embed ho i) Z → graphAt L i Q →
            ∀ y, belongs y (hG.embed ho V) → belongs y Z → belongs y (hG.embed ho Q)

variable [Countable M]

theorem groundLaver.cs_prepare (hl : groundLaver P R w) (ho : forcingOrder P R t)
    (hw : omegaSet w) (hE : groundLabelAlphabet w B E)
    (hg : groundWidth w g) (hh : groundWidth w h) (hd : groundWidth w d)
    (hgh : ∀ i a b, graphAt g i a → graphAt h i b → ∀ W, groundProduct W b b → embeds W a)
    (hhd : ∀ i a b, graphAt h i a → graphAt d i b → ∀ W, groundProduct W b b → embeds W a)
    (A : M) : ∃ T K, ∀ U, groundCSEval U → belongs T U → belongs K U →
      groundCSRead ho w g d E A U := by
  obtain ⟨C,X,I,hi⟩ := ho.laver_carrier w B
  obtain ⟨J,D₀,hJ,hD₀,hdiag⟩ := ho.cs_diagonal_map hw hh hd hhd A
  obtain ⟨A',hJ'⟩ := hJ
  have hJ : functionOn J D₀ := ⟨A',hJ'⟩
  obtain ⟨F,D₁,hF,hmap⟩ := hi.normalizer ho hw hE hg hh A'
  let φ : Code 4 := exQ (graphAtF 0 2 4 ⊓ graphAtF 1 4 3)
  have hφ (y x : M) : φ.Realize default (Fin.snoc (Fin.snoc ![J,F] y) x) ↔
      ∃ z, graphAt J y z ∧ graphAt F z x := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
    rfl
  obtain ⟨K,hK,hcomp⟩ := ground_uniformize D₀ φ ![J,F] (by
    intro y hy
    obtain ⟨hyA,hyN⟩ := (hD₀ y).mp hy
    obtain ⟨N,hN,_⟩ := hdiag ⟨y,hyN⟩ hyA
    obtain ⟨x,hx,_⟩ := hmap N (hJ'.value hy hN)
    exact ⟨x,(hφ y x).mpr ⟨N.val,hN,hx⟩⟩)
  obtain ⟨T,ht⟩ := ground_laver_test_table P R t w I
  refine ⟨T,K,?_⟩
  intro U hev hTU hKU q hmaster Y hyA hyU G hG hqG hy
  let _ := hG.zfc ho
  have hyD := (hD₀ _).mpr ⟨hyA,Y.property⟩
  obtain ⟨N,hN,hN'⟩ := hdiag Y hyA
  obtain ⟨x,hx,hxI,Z,hZ,hZ'⟩ := hmap N (hJ'.value hyD hN)
  obtain ⟨x',hx',_⟩ := hK.entry hyD
  obtain ⟨z,hz,hz'⟩ := (hφ _ _).mp (hcomp _ _ hx')
  obtain rfl := hJ.single hz hN
  obtain rfl := hF.single hz' hx
  have hxU := hev.1 _ _ _ hKU hyU hx' _ hK
  obtain ⟨hsl,hdg⟩ := hN' G hG hy
  obtain ⟨_,hn,hclip⟩ := hZ' G hG hsl
  obtain ⟨_,_,hpk⟩ := hE.packets hw hh
  obtain ⟨T',J',he,hr⟩ := ht.entry hxI
  obtain ⟨z,hz,hz'⟩ := he
  have hzU := hev.1 _ _ _ hTU hxU hz' _ ht.1
  obtain ⟨hT'U,hJ'U⟩ := hev.2 z T' J' hzU hz
  have hclJ : ∀ a v, belongs a U → graphAt J' a v → belongs v U :=
    fun a v ha hv => hev.1 J' a v hJ'U ha hv T' hr.2.1
  obtain ⟨L,hLu,hL,hcov⟩ :=
    hr.master ho Z hZ (hr.dense hl ho hpk hg hgh Z hZ) hT'U hclJ hmaster hG hqG hn
  refine ⟨L,hLu,hL,?_⟩
  intro i b hi hb k hkb W hW V Z' Q hV hZ' hQ y hyV hyZ
  obtain ⟨Q',hQ',_⟩ := hn.1.entry ((hG.embed_mem ho i w).mpr hi)
  obtain ⟨V',Z'',hV',hZ'',hQy⟩ := hclip _ _ hQ'
  have he' : functionOn (hG.embed ho E) (hG.embed ho w) := by
    obtain ⟨C,hC⟩ := hE.1
    exact ⟨_,hG.embed_function ho hC⟩
  obtain rfl := he'.single hV' ((hG.embed_graph ho E i V).mpr hV)
  apply hcov _ _ _ _ hV' hQ' ((hG.embed_graph ho L i Q).mpr hQ) y hyV
  apply (hQy y).mpr
  refine ⟨hyV,(hdg _ _ _ hZ'' ((hG.embed_graph ho d i b).mpr hb) y).mpr ?_⟩
  exact ⟨_,(hG.embed_mem ho k b).mpr hkb,W,Z',hW,hZ',hyZ⟩

omit [Countable M] in
/-- A single H precedes the choice of the forcing, the master, and the generic.
At a prefix one supplies a previously prepared reading on the same U. -/
theorem groundSlalom.cs_family_select (hw : omegaSet w)
    (hf : groundWidth w f) (hg : groundWidth w g)
    (hfg : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (hu : embeds U w) (hinit : groundSlalom w g D) :
    ∃ H, groundSlalom w f H ∧
      (∀ i X Y, graphAt D i X → graphAt H i Y → isSubset X Y) ∧
      ∀ P R t (ho : forcingOrder P R t) d m E A,
        groundWidth w d → groundLaverCutoffs w d m → groundCSRead ho w g d E A U →
        ∀ q, groundMasterOn P R U q →
          ∀ Y : GroundName P, belongs Y.val A → belongs Y.val U →
            ∀ (G : Set M) (hG : GroundGeneric P R G), q ∈ G →
              groundCSLists (hG.embed ho w) (hG.embed ho d) (hG.interpret ho.preorder Y) →
              ∀ n, belongs n w → ∃ k l T, belongs k w ∧ belongs n k ∧
                graphAt m k l ∧ belongs n l ∧
                graphAt (hG.interpret ho.preorder Y) (hG.embed ho k) T ∧
                ∀ i, belongs i w → ¬ belongs i l → ∀ V Z K,
                  graphAt E i V → graphAt T (hG.embed ho i) Z → graphAt H i K →
                  ∀ y, belongs y (hG.embed ho V) → belongs y Z → belongs y (hG.embed ho K) := by
  obtain ⟨H,hH,hD,he⟩ := groundSlalom.hull_envelope hw hf hg hfg hu hinit
  refine ⟨H,hH,hD,?_⟩
  intro P R t ho d m E A hd hm hread q hmaster Y hyA hyU G hG hqG hy n hnw
  let _ := hG.zfc ho
  obtain ⟨L,hLu,hL,hcov⟩ := hread q hmaster Y hyA hyU G hG hqG hy
  obtain ⟨a,ha,htail⟩ := he L hLu hL
  obtain ⟨k,hk,hak,hnk⟩ := hw.bound_step ha hnw
  obtain ⟨l,hlw,hkl,_⟩ := hm.1.2 k hk
  obtain ⟨W,hW,_⟩ := hy.1.entry ((hG.embed_mem ho k w).mpr hk)
  have hkl' := (hm.2 _ _ hkl).1
  refine ⟨k,l,W,hk,hnk,hkl,(hw.member_ordinal hlw).1 k hkl' n hnk,hW,?_⟩
  intro i hi hil V Z K hV hZ hK y hyV hyZ
  have hia : ¬ belongs i a := fun e => hil ((hw.member_ordinal hlw).1 k hkl' i (hak i e))
  obtain ⟨b,_,hb,_⟩ := hd.1.2 i hi
  obtain ⟨Q,hQ,_⟩ := hL.1.entry hi
  apply (hG.embed_subset ho Q K).mpr (htail i hi hia Q K hQ hK) y
  exact hcov i b hi hb k ((hm.2 _ _ hkl).2 i b hb hil) W hW V Z Q hV hZ hQ y hyV hyZ

end Michael.Internal
