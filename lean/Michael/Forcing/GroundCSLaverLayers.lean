module

public import Michael.Forcing.GroundCSLaverReadCode
public import Michael.Forcing.GroundHistoryParameters

/-!
# Uniformizing the tests over an internal interval of stages

No supplied parameter map is needed. For each cut i in D the layer
is assumed to have the Laver property. An internal graph chooses the
two preparation parameters simultaneously for all i. One closure
operation then enables reading at every i in D ∩ U. The name set A is
fixed in advance and may contain codes for different prefixes.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w f g h d m U A S B E D p q P R t H X T K I V C : M}

theorem groundCSRead.layers (hw : omegaSet w) (hE : groundLabelAlphabet w B E)
    (hg : groundWidth w g) (hh : groundWidth w h) (hd : groundWidth w d)
    (hgh : ∀ i a b, graphAt g i a → graphAt h i b → ∀ W, groundProduct W b b → embeds W a)
    (hhd : ∀ i a b, graphAt h i a → graphAt d i b → ∀ W, groundProduct W b b → embeds W a)
    (hl : ∀ i, belongs i D → ∃ P R t, groundLayer T C w i P R ∧
      forcingOrder P R t ∧ groundLaver P R w) (A S : M) :
    ∃ X, isSubset S X ∧ transitiveSet X ∧
      groundClosedSets w X (fun U => ∀ i, belongs i D → belongs i U →
        ∀ P R, groundLayer T C w i P R →
          ∃ t, ∃ ho : forcingOrder P R t, groundCSRead ho w g d E A U) := by
  let φ : Code 9 := exQ (exQ (exQ (exQ (exQ
    (groundLayerF 0 1 2 7 9 10 ⊓ (forcingOrderF 9 10 11 ⊓
      (pairCodeF 8 12 13 ⊓ allQ (impQ (groundCSEvalF 14) (impQ (belongsF 12 14)
        (impQ (belongsF 13 14) (groundCSReadCodeF 9 10 11 2 3 4 5 6 14)))))))))))
  let v : Fin 7 → M := ![T,C,w,g,d,E,A]
  have hφ (i z : M) : φ.Realize default (Fin.snoc (Fin.snoc v i) z) ↔
      ∃ P R t J K, groundLayer T C w i P R ∧ forcingOrder P R t ∧ pairCode z J K ∧
        ∀ U, groundCSEval U → belongs J U → belongs K U → groundCSReadCode P R t w g d E A U := by
    simp only [φ,v,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundLayer,realize_forcingOrder,
      realize_pairCode,realize_groundCSEval,realize_belongs,realize_groundCSReadCode]
    rfl
  obtain ⟨F,hF,hentry⟩ := ground_uniformize D φ v (by
    intro i hi
    obtain ⟨P,R,t,hiP,ho,hL⟩ := hl i hi
    obtain ⟨J,K,he⟩ := hL.cs_prepare ho hw hE hg hh hd hgh hhd A
    obtain ⟨z,hz⟩ := pairCode_exists J K
    refine ⟨z,(hφ i z).mpr ⟨P,R,t,J,K,hiP,ho,hz,?_⟩⟩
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
  obtain ⟨P',R',t,J,K,hiP',ho,hp,he⟩ := (hφ i z).mp (hentry i z hz)
  obtain ⟨rfl,rfl⟩ := hiP.unique hiP'
  have hzU := hev.1 F i z (hc i hiU) hiU hz D hF
  obtain ⟨hj,hk⟩ := hev.2 z J K hzU hp
  exact ⟨t,ho,(ho.cs_read_code w g d E A U).mp (he U hev hj hk)⟩

end Michael.Internal
