module

public import Michael.Forcing.GroundCSLaverReadCode

/-! # Simultaneous Laver reading on an internal sequence of preorders

All three codes, including the specified top, are selected by the
given maps. No presentation of the preorders as history layers and
no properness assumption is needed. This applies to actual quotients.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w g h d B E A D T : M}

theorem groundCSRead.maps (hw : omegaSet w) (hE : groundLabelAlphabet w B E)
    (hg : groundWidth w g) (hh : groundWidth w h) (hd : groundWidth w d)
    (hgh : ∀ i a b, graphAt g i a → graphAt h i b → ∀ W, groundProduct W b b → embeds W a)
    (hhd : ∀ i a b, graphAt h i a → graphAt d i b → ∀ W, groundProduct W b b → embeds W a)
    (hA : functionOn A w) (hD : functionOn D w) (hT : functionOn T w)
    (hl : ∀ n P R t, belongs n w → graphAt A n P → graphAt D n R → graphAt T n t →
      forcingOrder P R t ∧ groundLaver P R w) (Y S : M) :
    ∃ X, isSubset S X ∧ transitiveSet X ∧
      groundClosedSets w X (fun U => ∀ n P R t, belongs n w → belongs n U →
        graphAt A n P → graphAt D n R → graphAt T n t →
          ∀ ho : forcingOrder P R t, groundCSRead ho w g d E Y U) := by
  let φ : Code 10 := exQ (exQ (exQ (exQ (exQ
    (graphAtF 0 8 10 ⊓ (graphAtF 1 8 11 ⊓ (graphAtF 2 8 12 ⊓
      (pairCodeF 9 13 14 ⊓ allQ (impQ (groundCSEvalF 15) (impQ (belongsF 13 15)
        (impQ (belongsF 14 15) (groundCSReadCodeF 10 11 12 3 4 5 6 7 15))))))))))))
  let v : Fin 8 → M := ![A,D,T,w,g,d,E,Y]
  have hφ (i z : M) : φ.Realize default (Fin.snoc (Fin.snoc v i) z) ↔
      ∃ P R t J K, graphAt A i P ∧ graphAt D i R ∧ graphAt T i t ∧ pairCode z J K ∧
        ∀ U, groundCSEval U → belongs J U → belongs K U → groundCSReadCode P R t w g d E Y U := by
    simp only [φ,v,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_graphAt,
      realize_pairCode,realize_groundCSEval,realize_belongs,realize_groundCSReadCode]
    rfl
  obtain ⟨F,hF,hentry⟩ := ground_uniformize w φ v (by
    intro i hi
    obtain ⟨P,hiP,_⟩ := hA.entry hi
    obtain ⟨R,hiR,_⟩ := hD.entry hi
    obtain ⟨t,hit,_⟩ := hT.entry hi
    obtain ⟨ho,hL⟩ := hl i P R t hi hiP hiR hit
    obtain ⟨J,K,he⟩ := hL.cs_prepare ho hw hE hg hh hd hgh hhd Y
    obtain ⟨z,hz⟩ := pairCode_exists J K
    refine ⟨z,(hφ i z).mpr ⟨P,R,t,J,K,hiP,hiR,hit,hz,?_⟩⟩
    intro U hu hj hk
    exact (ho.cs_read_code w g d E Y U).mpr (he U hu hj hk))
  obtain ⟨Z,hZ⟩ := doubleton_exists S F
  obtain ⟨X,hZX,hX⟩ := ground_transitive_bound Z
  have hSX := hX Z hZX S ((hZ S).mpr (.inl rfl))
  have hFX := hX Z hZX F ((hZ F).mpr (.inr rfl))
  refine ⟨X,hX S hSX,hX,?_⟩
  apply ((groundClosedSets.cs_eval hw hX).and hw (groundClosedSets.constant hw hFX)).imp
  rintro U _ _ ⟨hev,hc⟩ i P R t hi hiU hiP hiR hit ho
  obtain ⟨z,hz,_⟩ := hF.entry hi
  obtain ⟨P',R',t',J,K,hiP',hiR',hit',hp,he⟩ := (hφ i z).mp (hentry i z hz)
  obtain rfl := hA.single hiP' hiP
  obtain rfl := hD.single hiR' hiR
  obtain rfl := hT.single hit' hit
  have hzU := hev.1 F i z (hc i hiU) hiU hz w hF
  obtain ⟨hj,hk⟩ := hev.2 z J K hzU hp
  exact (ho.cs_read_code w g d E Y U).mp (he U hev hj hk)

end Michael.Internal
