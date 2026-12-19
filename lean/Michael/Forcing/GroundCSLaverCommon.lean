module

public import Michael.Forcing.GroundCSLaverSystem

/-!
# The common hull and envelope for the limit step

The initial interpretation may be any ground word v chosen after the
hull. H works for the whole iteration below the final cut, not merely
for one stage, and is fixed before the candidate names and generics.
The conclusion about a candidate is restricted to its letters in E.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w κ K D V A X B E f g d m S v Seed : M}

theorem groundWidth.singleton_rows (hg : groundWidth w g) (hv : functionOn v w) :
    ∃ L, groundSlalom w g L ∧
      ∀ i x Y, graphAt v i x → graphAt L i Y → belongs x Y := by
  let φ : Code 3 := exQ (graphAtF 0 1 3 ⊓ singletonSetF 2 3)
  obtain ⟨L,hL,hr⟩ := ground_uniformize w φ ![v] (by
    intro i hi
    obtain ⟨x,hx,_⟩ := hv.entry hi
    obtain ⟨Y,hY⟩ := doubleton_exists x x
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_singletonSet]
    exact ⟨Y,x,hx,singleton_iff.mpr hY⟩)
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_singletonSet] at hr
  change ∀ i Y, graphAt L i Y → ∃ x, graphAt v i x ∧ singletonSet Y x at hr
  refine ⟨L,⟨hL,?_⟩,?_⟩
  · intro i Y hY a ha
    obtain ⟨x,_,hxy⟩ := hr i Y hY
    have hne : ∃ z, belongs z a := by
      by_contra hn
      exact hg.2.1 i a ha (fun z hz => hn ⟨z,hz⟩)
    obtain ⟨z,hz⟩ := hne
    obtain ⟨F,hF,_⟩ := ground_definable_function Y a (sameF 2 0) ![z] (fun _ y => y = z)
      (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨z,rfl,fun _ e => e⟩)
      (fun _ _ _ e => e.symm ▸ hz)
    have hF' : functionOn F Y := ⟨a,hF⟩
    refine ⟨F,hF,?_⟩
    rintro b c _ ⟨hb,hc⟩
    exact ((hxy b).mp (hF'.domain hb)).trans ((hxy c).mp (hF'.domain hc)).symm
  · intro i x Y hx hY
    obtain ⟨x',hx',hxy⟩ := hr i Y hY
    exact (hxy x).mpr (hv.single hx hx')

variable [Countable M]

theorem groundHistoryParameters.cs_common_envelope (ha : groundHistoryParameters κ C w D V A)
    (hw : omegaSet w) (hk : ordinalSet κ) (hc : groundAlphabet κ K C)
    (ht : groundRules T κ C w)
    (hsep : ∀ i, ordinalSet i → isSubset i κ →
      ∀ P R, groundLayer T C w i P R → separativeOn P R)
    (hstep : groundClosedSets w A (fun U => ∀ i, belongs i κ → belongs i U →
      groundLayerAdvance T C w i U))
    (hl : ∀ i, belongs i κ → ∀ P R, groundLayer T C w i P R → groundLaver P R w)
    (hE : groundLabelAlphabet w B E) (hf : groundWidth w f)
    (S : M) (hseed : embeds Seed w) :
    ∃ U d m, isSubset Seed U ∧ isSubset w U ∧ groundMasterSystem T C w κ K U ∧
      groundWidth w d ∧ groundLaverCutoffs w d m ∧
      ∀ v, functionOn v w → ∃ H, groundSlalom w f H ∧
        (∀ i x Y, graphAt v i x → graphAt H i Y → belongs x Y) ∧
        ∀ j, belongs j κ → belongs j U → ∀ P R, groundLayer T C w j P R →
          ∃ t, ∃ ho : forcingOrder P R t, ∀ q, groundMasterOn P R U q →
            ∀ Y : GroundName P, belongs Y.val S → belongs Y.val U →
              ∀ (G : Set M) (hG : GroundGeneric P R G), q ∈ G →
                groundCSLists (hG.embed ho w) (hG.embed ho d) (hG.interpret ho.preorder Y) →
                ∀ n, belongs n w → ∃ k l W, belongs k w ∧ belongs n k ∧
                  graphAt m k l ∧ belongs n l ∧
                  graphAt (hG.interpret ho.preorder Y) (hG.embed ho k) W ∧
                  ∀ i, belongs i w → ¬ belongs i l → ∀ V' Z Q,
                    graphAt E i V' → graphAt W (hG.embed ho i) Z → graphAt H i Q →
                    ∀ y, belongs y (hG.embed ho V') → belongs y Z → belongs y (hG.embed ho Q) := by
  obtain ⟨D₀,hD₀⟩ := ground_union₂ Seed w
  have hD : embeds D₀ w := embeds_union_omega hw hseed (embeds.refl w) (fun _ e => (hD₀ _).mp e)
  obtain ⟨A',hA'⟩ := ground_union₂ A D₀
  have hA : isSubset A A' := fun _ e => (hA' _).mpr (.inl e)
  obtain ⟨X,g,d,m,hAX,_,hg,hd,hm,hfg,F,hF,hcl⟩ :=
    (ha.cs_widen hA).cs_systems hw hk hc ht hsep (ha.cs_advance hw hk hA hstep) hl hE hf S
  have hDX : isSubset D₀ X := fun _ e => hAX _ ((hA' _).mpr (.inr e))
  obtain ⟨U,hDU,hUX,hu,hclosed⟩ := hF.close hw hDX hD
  obtain ⟨hsys,hread⟩ := hcl U hUX hu hclosed
  refine ⟨U,d,m,fun _ e => hDU _ ((hD₀ _).mpr (.inl e)),
    fun _ e => hDU _ ((hD₀ _).mpr (.inr e)),hsys,hd,hm,?_⟩
  intro v hv
  obtain ⟨L,hL,hvL⟩ := hg.singleton_rows hv
  obtain ⟨H,hH,hLH,hsel⟩ := groundSlalom.cs_family_select hw hf hg hfg hu hL
  refine ⟨H,hH,?_,?_⟩
  · intro i x Y hx hY
    obtain ⟨Z,hZ,_⟩ := hL.1.entry (hv.domain hx)
    exact hLH i Z Y hZ hY x (hvL i x Z hx hZ)
  · intro j hj hju P R hjP
    obtain ⟨t,ho,hr⟩ := hread j hj hju P R hjP
    exact ⟨t,ho,hsel P R t ho d m E S hd hm hr⟩

end Michael.Internal
