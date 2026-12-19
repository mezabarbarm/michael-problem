module

public import Michael.Forcing.GroundFinalContinuum
public import Michael.Forcing.GroundPrefixRealFamily

/-! # Uniform families of prefix names with support below the given cut -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q S F w V W A B K κ I C T L β b X Y : M}

def groundStageBitFamily (P R X β Y : M) : Prop :=
  groundStageBitCover P R X β Y ∧
    ∀ V, belongs V Y → groundBits P R X V ∧ groundAtBits P β V

def groundStageBitFamilyF (P R X β Y : Fin n) : Code n :=
  groundStageBitCoverF P R X β Y ⊓ allQ (impQ (belongsF (Fin.last n) Y.castSucc)
    (groundBitsF P.castSucc R.castSucc X.castSucc (Fin.last n) ⊓
      groundAtBitsF P.castSucc β.castSucc (Fin.last n)))

theorem realize_groundStageBitFamily (P R X β Y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundStageBitFamilyF P R X β Y).Realize e v ↔
      groundStageBitFamily (v P) (v R) (v X) (v β) (v Y) := by
  simp only [groundStageBitFamilyF,groundStageBitFamily,allQ,impQ,
    BoundedFormula.realize_inf,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_groundStageBitCover,realize_belongs,realize_groundBits,realize_groundAtBits,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundPrefixStage.project_bits_on (hf : groundPrefixStage P R T C w β Q S b F)
    (ho : preorderOn P R) (hv : groundBits P R X V)
    (hd : ∀ i A, graphAt V i A → groundDepends F A) :
    ∃ W, groundBits Q S X W ∧ groundBitTransport F V W := by
  let φ : Code 4 := exQ (graphAtF 0 2 4 ⊓ groundGraphImageF 1 4 3)
  have eq (i B : M) : φ.Realize default (Fin.snoc (Fin.snoc ![V,F] i) B) ↔
      ∃ A, graphAt V i A ∧ groundGraphImage F A B := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundGraphImage]
    rfl
  obtain ⟨D,W,hW,he⟩ := ground_function X φ ![V,F] (by
    intro i hi
    simp only [eq]
    obtain ⟨A,hA,_⟩ := hv.1.entry hi
    obtain ⟨B,hB,hu⟩ := ground_graph_image hf.proj.graph (hv.2 _ _ hA).1.1
    refine ⟨B,⟨A,hA,hB⟩,?_⟩
    rintro B' ⟨A',hA',hB'⟩
    obtain rfl := hv.1.single hA hA'
    exact hu _ hB')
  simp only [eq] at he
  have hw' : functionOn W X := ⟨D,hW.1⟩
  refine ⟨W,⟨hw',?_⟩,?_⟩
  · intro i B hB
    obtain ⟨A,hA,himg⟩ := (he i (hw'.domain hB) B).mp hB
    exact hf.regular_image ho (hv.2 _ _ hA) (hd i A hA) himg
  · intro i A B hA hB p a hp
    obtain ⟨A',hA',himg⟩ := (he i (hw'.domain hB) B).mp hB
    obtain rfl := hv.1.single hA hA'
    exact (hd i A hA).read himg hp

theorem groundBitTransport.at_stage (h : groundBitTransport F V W)
    (hf : groundPrefixStage P R T C w β Q S b F) (hh : groundHistories P κ C w)
    (hv : groundBits P R X V) (hw : groundBits Q S X W) : groundAtBits P β V := by
  intro i A hi p q a hp hq hpa hqa hpA
  obtain ⟨B,hB,_⟩ := hw.1.entry (hv.1.domain hi)
  exact (h i A B hi hB q a ((hf.restrict.at_iff hh hq a).mpr hqa)).mpr
    ((h i A B hi hB p a ((hf.restrict.at_iff hh hp a).mpr hpa)).mp hpA)

theorem groundPrefixStage.bit_family (hf : groundPrefixStage P R T C w β Q S b F)
    (hh : groundHistories P κ C w) (ho : preorderOn P R)
    (hy : groundBitCover Q S X Y) (hY : embeds Y K) :
    ∃ Z, groundStageBitFamily P R X β Z ∧ embeds Z K := by
  obtain ⟨D,hD⟩ := ground_separate Y (groundBitsF 0 1 2 3) ![Q,S,X]
  have hd (W : M) : belongs W D ↔ belongs W Y ∧ groundBits Q S X W := by
    simp only [hD,realize_groundBits]
    rfl
  obtain ⟨G,hG,he⟩ := ground_uniformize D (groundBitsF 0 1 2 5 ⊓ groundBitTransportF 3 5 4)
    ![P,R,X,F] (by
      intro W hw
      simp only [BoundedFormula.realize_inf,realize_groundBits,realize_groundBitTransport]
      exact hf.proj.lift_bits ho ((hd W).mp hw).2)
  simp only [BoundedFormula.realize_inf,realize_groundBits,realize_groundBitTransport] at he
  obtain ⟨Z,hZ,_⟩ := hG.range
  refine ⟨Z,⟨?_,?_⟩,(hG.onto hZ).reverse.trans (hY.of_subset (fun _ h => ((hd _).mp h).1))⟩
  · intro V hv hat p hp
    have ff : functionOn F P := ⟨Q,hf.proj.graph⟩
    obtain ⟨W,hw,hw'⟩ := hf.project_bits_on ho hv
      (fun i A hA r s a hr hs => hat i A hA r s a (ff.domain hr) (ff.domain hs)
        (hf.restrict.2 _ _ hr) (hf.restrict.2 _ _ hs))
    obtain ⟨a,ha,hpa,_⟩ := hf.proj.graph.2 p hp
    obtain ⟨c,hca,W',hwY,hw'',hag⟩ := hy W hw a ha
    obtain ⟨V',hV',_⟩ := hG.entry ((hd W').mpr ⟨hwY,hw''⟩)
    have h' : groundBits P R X V' ∧ groundBitTransport F V' W' := he W' V' hV'
    obtain ⟨q,hqp,hqc⟩ := hf.proj.lift hpa hca
    exact ⟨q,hqp,V',(hZ _).mpr ⟨W',hV'⟩,h'.1,
      hw'.agree h'.2 hf.proj ho hv hw hw'' hqc hag⟩
  · intro V hV
    obtain ⟨W,hWV⟩ := (hZ V).mp hV
    have hw := ((hd W).mp (hG.domain hWV)).2
    have hv := he W V hWV
    exact ⟨hv.1,hv.2.at_stage hf hh hv.1 hw⟩

theorem groundLabeled.stage_families (hl : groundLabeled T C K w κ L)
    (h : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ)
    (ho : preorderOn P R) (hp : groundProper P R w) (hX : embeds X w) :
    ∃ F, functionOn F κ ∧ ∀ β Y, graphAt F β Y →
      groundStageBitFamily P R X β Y ∧ embeds Y K := by
  obtain ⟨F,hF,he⟩ := ground_uniformize κ
    (groundStageBitFamilyF 0 1 2 4 5 ⊓ embedsF 5 3) ![P,R,X,K] (by
      intro β hβ
      obtain ⟨Q,S,b,F,hf⟩ := h.prefixStage ht hh hr hβ
      obtain ⟨Y,hy,hYK⟩ := hl.prefix_cover h ht hh hr ho hp hβ hf
      obtain ⟨Z,hZ,hZK⟩ := hy.reindex hf.order.preorder hX hYK
      simp only [BoundedFormula.realize_inf,realize_groundStageBitFamily,realize_embeds]
      exact hf.bit_family hh ho hZ hZK)
  simp only [BoundedFormula.realize_inf,realize_groundStageBitFamily,realize_embeds] at he
  exact ⟨F,hF,he⟩

end Michael.Internal
