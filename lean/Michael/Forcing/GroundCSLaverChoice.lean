module

public import Michael.Forcing.GroundCSLaverDiagonal

/-!
# Simultaneous selection at the countable-cofinality step

The widths and cutoffs are chosen first. A single master and a single
old H then work for every raw sequence name from the hull and every
generic containing the master. Given a valid sequence, a candidate
index k above any requested n exists whose allowed letters from m(k)
on are all in H. Only letters in the old alphabet matter. The proof
builds the diagonal name and the normalized table index internally;
neither closure is assumed of an arbitrary externally chosen hull.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w f g h d m U A S B E D p q P R t H : M}

theorem groundProper.cs_laver_select (hp : groundProper P R w) (hw : omegaSet w)
    (hl : groundLaver P R w) (ho : forcingOrder P R t)
    (hE : groundLabelAlphabet w B E) (hf : groundWidth w f)
    (hg : groundWidth w g) (hh : groundWidth w h) (hd : groundWidth w d)
    (hfg : ∀ i a b, graphAt f i a → graphAt g i b → ∀ W, groundProduct W b b → embeds W a)
    (hgh : ∀ i a b, graphAt g i a → graphAt h i b → ∀ W, groundProduct W b b → embeds W a)
    (hhd : ∀ i a b, graphAt h i a → graphAt d i b → ∀ W, groundProduct W b b → embeds W a)
    (hm : groundLaverCutoffs w d m)
    (hinit : groundSlalom w g D) (A S : M) (hc : embeds S w) (hpP : belongs p P) :
    ∃ U q H, isSubset S U ∧ embeds U w ∧ belongs p U ∧ graphAt R q p ∧
      groundMasterOn P R U q ∧ groundSlalom w f H ∧
      (∀ i X Y, graphAt D i X → graphAt H i Y → isSubset X Y) ∧
      ∀ Y : GroundName P, belongs Y.val A → belongs Y.val U →
        ∀ (G : Set M) (hG : GroundGeneric P R G), q ∈ G →
          groundCSLists (hG.embed ho w) (hG.embed ho d) (hG.interpret ho.preorder Y) →
          ∀ n, belongs n w → ∃ k l T, belongs k w ∧ belongs n k ∧
            graphAt m k l ∧ belongs n l ∧
            graphAt (hG.interpret ho.preorder Y) (hG.embed ho k) T ∧
            ∀ i, belongs i w → ¬ belongs i l → ∀ V Z K,
              graphAt E i V → graphAt T (hG.embed ho i) Z → graphAt H i K →
              ∀ y, belongs y (hG.embed ho V) → belongs y Z → belongs y (hG.embed ho K) := by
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
  obtain ⟨U,q,hs,hu,hpU,hcl,hclK,hqp,hmaster⟩ := ht.hull_map hw hp hK S hc hpP
  obtain ⟨H,hH,hD,he⟩ := groundSlalom.hull_envelope hw hf hg hfg hu hinit
  refine ⟨U,q,H,hs,hu,hpU,hqp,hmaster,hH,hD,?_⟩
  intro Y hyA hyU G hG hqG hy
  let _ := hG.zfc ho
  have hyD := (hD₀ _).mpr ⟨hyA,Y.property⟩
  obtain ⟨N,hN,hN'⟩ := hdiag Y hyA
  obtain ⟨x,hx,hxI,Z,hZ,hZ'⟩ := hmap N (hJ'.value hyD hN)
  obtain ⟨x',hx',_⟩ := hK.entry hyD
  obtain ⟨z,hz,hz'⟩ := (hφ _ _).mp (hcomp _ _ hx')
  obtain rfl := hJ.single hz hN
  obtain rfl := hF.single hz' hx
  have hxU := hclK _ _ hyU hx'
  obtain ⟨hsl,hdg⟩ := hN' G hG hy
  obtain ⟨_,hn,hclip⟩ := hZ' G hG hsl
  obtain ⟨_,_,hpk⟩ := hE.packets hw hh
  obtain ⟨L,hLu,hL,hcov⟩ := ht.master hcl hl ho hmaster hpk hg hgh Z hZ hxI hxU hG hqG hn
  obtain ⟨a,ha,htail⟩ := he L hLu hL
  intro n hnw
  obtain ⟨k,hk,hak,hnk⟩ := hw.bound_step ha hnw
  obtain ⟨l,hlw,hkl,_⟩ := hm.1.2 k hk
  obtain ⟨W,hW,_⟩ := hy.1.entry ((hG.embed_mem ho k w).mpr hk)
  have hkl' := (hm.2 _ _ hkl).1
  refine ⟨k,l,W,hk,hnk,hkl,(hw.member_ordinal hlw).1 k hkl' n hnk,hW,?_⟩
  intro i hi hil V Z' K' hV hZ' hK' y hyV hyZ
  have hia : ¬ belongs i a := fun e => hil ((hw.member_ordinal hlw).1 k hkl' i (hak i e))
  obtain ⟨b,_,hb,_⟩ := hd.1.2 i hi
  obtain ⟨Q,hQ,_⟩ := hL.1.entry hi
  obtain ⟨Q',hQ',_⟩ := hn.1.entry ((hG.embed_mem ho i w).mpr hi)
  obtain ⟨V',Z'',hV',hZ'',hQy⟩ := hclip _ _ hQ'
  have he' : functionOn (hG.embed ho E) (hG.embed ho w) := by
    obtain ⟨C,hC⟩ := hE.1
    exact ⟨_,hG.embed_function ho hC⟩
  obtain rfl := he'.single hV' ((hG.embed_graph ho E i V).mpr hV)
  apply (hG.embed_subset ho Q K').mpr (htail i hi hia Q K' hQ hK') y
  apply hcov _ _ _ _ hV' hQ' ((hG.embed_graph ho L i Q).mpr hQ) y hyV
  apply (hQy y).mpr
  refine ⟨hyV,(hdg _ _ _ hZ'' ((hG.embed_graph ho d i b).mpr hb) y).mpr ?_⟩
  exact ⟨_,(hG.embed_mem ho k b).mpr ((hm.2 _ _ hkl).2 i b hb hil),W,Z',hW,hZ',hyZ⟩

end Michael.Internal
