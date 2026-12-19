module

public import Michael.Forcing.GroundCSLaverSystem

/-!
# Simultaneous preparation with prescribed widths and canonical blank tops

For matchings with separately constructed banks the widths must be fixed
before choosing the name set. A forcing preorder may have several top
conditions. Here the canonical blank history is chosen inside the
uniformization, not obtained by a spurious antisymmetry argument.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w f g h d m U A S B E D p q P R t H X T K I V C : M}

theorem groundCSRead.blank_layers (hw : omegaSet w) (hE : groundLabelAlphabet w B E)
    (hg : groundWidth w g) (hh : groundWidth w h) (hd : groundWidth w d)
    (hgh : ∀ i a b, graphAt g i a → graphAt h i b → ∀ W, groundProduct W b b → embeds W a)
    (hhd : ∀ i a b, graphAt h i a → graphAt d i b → ∀ W, groundProduct W b b → embeds W a)
    (hl : ∀ i, belongs i D → ∃ P R t, groundLayer T C w i P R ∧
      groundBlank t i ∧ forcingOrder P R t ∧ groundLaver P R w) (A S : M) :
    ∃ X, isSubset S X ∧ transitiveSet X ∧
      groundClosedSets w X (fun U => ∀ i, belongs i D → belongs i U →
        ∀ P R, groundLayer T C w i P R →
          ∃ t, groundBlank t i ∧ ∃ ho : forcingOrder P R t, groundCSRead ho w g d E A U) := by
  let φ : Code 9 := exQ (exQ (exQ (exQ (exQ
    (groundLayerF 0 1 2 7 9 10 ⊓ (groundBlankF 11 7 ⊓ (forcingOrderF 9 10 11 ⊓
      (pairCodeF 8 12 13 ⊓ allQ (impQ (groundCSEvalF 14) (impQ (belongsF 12 14)
        (impQ (belongsF 13 14) (groundCSReadCodeF 9 10 11 2 3 4 5 6 14))))))))))))
  let v : Fin 7 → M := ![T,C,w,g,d,E,A]
  have hφ (i z : M) : φ.Realize default (Fin.snoc (Fin.snoc v i) z) ↔
      ∃ P R t J K, groundLayer T C w i P R ∧ groundBlank t i ∧ forcingOrder P R t ∧ pairCode z J K ∧
        ∀ U, groundCSEval U → belongs J U → belongs K U → groundCSReadCode P R t w g d E A U := by
    simp only [φ,v,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundLayer,realize_forcingOrder,realize_groundBlank,
      realize_pairCode,realize_groundCSEval,realize_belongs,realize_groundCSReadCode]
    rfl
  obtain ⟨F,hF,hentry⟩ := ground_uniformize D φ v (by
    intro i hi
    obtain ⟨P,R,t,hiP,hb,ho,hL⟩ := hl i hi
    obtain ⟨J,K,he⟩ := hL.cs_prepare ho hw hE hg hh hd hgh hhd A
    obtain ⟨z,hz⟩ := pairCode_exists J K
    refine ⟨z,(hφ i z).mpr ⟨P,R,t,J,K,hiP,hb,ho,hz,?_⟩⟩
    intro U hu hj hk
    exact (ho.cs_read_code w g d E A U).mpr (he U hu hj hk))
  obtain ⟨Z,hZ⟩ := doubleton_exists S F
  obtain ⟨X,hZX,hX⟩ := ground_transitive_bound Z
  have hSX := hX Z hZX S ((hZ S).mpr (.inl rfl))
  have hFX := hX Z hZX F ((hZ F).mpr (.inr rfl))
  refine ⟨X,hX S hSX,hX,?_⟩
  apply ((groundClosedSets.cs_eval hw hX).and hw (groundClosedSets.constant hw hFX)).imp
  rintro U _ _ ⟨hev,hc⟩ i hi hiU P R hiP
  obtain ⟨z,hz,_⟩ := hF.entry hi
  obtain ⟨P',R',t,J,K,hiP',hb,ho,hp,he⟩ := (hφ i z).mp (hentry i z hz)
  obtain ⟨rfl,rfl⟩ := hiP.unique hiP'
  have hzU := hev.1 F i z (hc i hiU) hiU hz D hF
  obtain ⟨hj,hk⟩ := hev.2 z J K hzU hp
  exact ⟨t,hb,ho,(ho.cs_read_code w g d E A U).mp (he U hev hj hk)⟩


variable {κ : M}

theorem groundHistoryParameters.cs_blank_systems (ha : groundHistoryParameters κ C w D V A)
    (hw : omegaSet w) (hk : ordinalSet κ) (hc : groundAlphabet κ K C)
    (ht : groundRules T κ C w)
    (hsep : ∀ i, ordinalSet i → isSubset i κ →
      ∀ P R, groundLayer T C w i P R → separativeOn P R)
    (hstep : groundClosedSets w A (fun U => ∀ i, belongs i κ → belongs i U →
      groundLayerAdvance T C w i U))
    (hl : ∀ i, belongs i κ → ∀ P R, groundLayer T C w i P R → groundLaver P R w)
    (hE : groundLabelAlphabet w B E) (hg : groundWidth w g)
    (hh : groundWidth w h) (hd : groundWidth w d) (_hm : groundLaverCutoffs w d m)
    (hgh : ∀ i a b, graphAt g i a → graphAt h i b → ∀ W, groundProduct W b b → embeds W a)
    (hhd : ∀ i a b, graphAt h i a → graphAt d i b → ∀ W, groundProduct W b b → embeds W a)
    (S : M) :
    ∃ X, isSubset A X ∧ transitiveSet X ∧
      groundClosedSets w X (fun U => groundMasterSystem T C w κ K U ∧
        ∀ i, belongs i κ → belongs i U → ∀ P R, groundLayer T C w i P R →
          ∃ t, groundBlank t i ∧ ∃ ho : forcingOrder P R t, groundCSRead ho w g d E S U) := by
  have hl' : ∀ i, belongs i κ → ∃ P R t, groundLayer T C w i P R ∧
      groundBlank t i ∧ forcingOrder P R t ∧ groundLaver P R w := by
    intro i hi
    obtain ⟨P,R,t,hP,hR,hb,ho⟩ := ht.order hc (hk.1 i hi) (hk.member hi).1
    exact ⟨P,R,t,⟨hP,hR⟩,hb,ho,hl i hi P R ⟨hP,hR⟩⟩
  obtain ⟨X,hAX,hX,hread⟩ := groundCSRead.blank_layers hw hE hg hh hd hgh hhd hl' S A
  have hsys := (ha.cs_widen hAX).systems hw hk hc ht hsep (ha.cs_advance hw hk hAX hstep)
  exact ⟨X,hAX,hX,hsys.and hw hread⟩

end Michael.Internal
