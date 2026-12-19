module

public import Michael.Forcing.GroundGenericFactorHulls

/-!
# Matching hulls with the initial data of a quotient program

The lower bound Y on the ambient parameter set is chosen before all
the new requirements. It suffices to insert the two cuts, the first
carrier, and the two labels into the extension hull. The cuts belong
to the original hull by matching, not by a closure assumption at
every cut of the iteration.
-/


@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

variable {A V γ : M} {pres : M → Prop}

theorem GroundGeneric.match_chart_hulls [Countable M] (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hproper : groundProper P R w)
    (ha : groundParameters P R A) (hvA : isSubset V A) (hpv : isSubset P V)
    (hsets : ∀ D, isSubset D V → belongs D A)
    (hrels : ∀ J, (∀ z, belongs z J → ∃ x, belongs x V ∧ ∃ d, belongs d V ∧ pairCode z x d) →
      belongs J A)
    (hγA : belongs γ A) {S : hg.Extension ho.preorder} (hS : isSubset S (hg.embed ho V))
    (hcl : groundClosedSets w A pres) :
    ∃ Y, ∀ X (pred : hg.Extension ho.preorder → Prop), isSubset Y X → transitiveSet X →
      groundClosedSets (hg.embed ho w) X pred → ∀ i Q r q, belongs i A →
      isSubset Q (hg.embed ho V) → belongs r S → belongs q Q →
      ∃ E U, isSubset E A ∧ embeds E w ∧ pres E ∧ isSubset U X ∧ embeds U (hg.embed ho w) ∧
        pred U ∧ isSubset (hg.embed ho w) U ∧ belongs r U ∧ belongs q U ∧
        belongs γ E ∧ belongs i E ∧ belongs Q U ∧
        (∀ S Q Z, isSubset S V → isSubset Q (hg.embed ho V) → belongs Q U →
          groundFactorHull hg ho S E Q Z U) ∧
        intersectionSet (hg.embed ho E) U (hg.embed ho A) ∧ ∃ p ∈ G, groundMasterOn P R E p := by
  let _ := hg.zfc ho
  have hω := hg.embed_omega ho hw
  obtain ⟨W,hW⟩ := ground_powerset (hg.embed ho V)
  obtain ⟨B,hB⟩ := ground_union₂ W (hg.embed ho w)
  obtain ⟨Y,hY⟩ := ground_union₂ (hg.embed ho A) B
  refine ⟨Y,?_⟩
  intro X pred hy hX hpred i Q r q hi hQ hr hq
  have hAX : isSubset (hg.embed ho A) X := fun x hx => hy x ((hY x).mpr (.inl hx))
  have hwX : isSubset (hg.embed ho w) X :=
    fun x hx => hy x ((hY x).mpr (.inr ((hB x).mpr (.inr hx))))
  have hpow : ∀ D, isSubset D (hg.embed ho V) → belongs D X :=
    fun D hd => hy D ((hY D).mpr (.inr ((hB D).mpr (.inl ((hW D).mpr hd)))))
  have hrX := hX S (hpow S hS) r hr
  have hQX := hpow Q hQ
  have hiA := (hg.embed_mem ho i A).mpr hi
  have hγA' := (hg.embed_mem ho γ A).mpr hγA
  have hwc := groundClosedSets.members hω (embeds.refl _) hwX
  have hc := (groundClosedSets.constant hω hrX).and hω
    ((groundClosedSets.constant hω (hX Q hQX q hq)).and hω
      ((groundClosedSets.constant hω (hAX _ hγA')).and hω
        ((groundClosedSets.constant hω (hAX _ hiA)).and hω (groundClosedSets.constant hω hQX))))
  obtain ⟨E,U,hE,hEw,hpe,hu,huw,⟨hpu,hwu,hr',hq',hγ',hi',hQ'⟩,hf,he,hm⟩ :=
    hg.match_factor_hulls ho hw hproper ha hAX hvA hpv hsets hrels hpow hcl
      (hpred.and hω (hwc.and hω hc))
  obtain ⟨e,hew,_⟩ := hω.1.1
  have heu := hwu e hew
  refine ⟨E,U,hE,hEw,hpe,hu,huw,hpu,hwu,hr' e heu,hq' e heu,?_,?_,hQ' e heu,hf,he,hm⟩
  · exact (hg.embed_mem ho γ E).mp ((he _).mpr ⟨hγ' e heu,hγA'⟩)
  · exact (hg.embed_mem ho i E).mp ((he _).mpr ⟨hi' e heu,hiA⟩)

end Michael.Internal
