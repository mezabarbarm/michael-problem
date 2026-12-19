module

public import Michael.Forcing.GroundSmallBounded
public import Michael.Forcing.GroundOrdinalSquare

/-! # Reduction of an arbitrary product counterexample to an internal rank -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w K κ B X T P F : M}

theorem ground_rank_from_cover (hw : omegaSet w) (hK : groundHartogs w K)
    (hκ : groundHartogs K κ) (hB : baireSpace B w) (hBκ : embeds B κ)
    (hbound : groundSmallBounded B w K) (ht : topology X T) (hX : lindelof X T w)
    (hP : cartesian P X B) (hc : covers P F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w)
    (hbad : ∀ E, isSubset E F → embeds E w → ¬covers P E) :
    ∃ R, groundRankData R B w κ := by
  have hwK := hK.above hw.ordinal
  have hKκ := hκ.above hK.cardinal.1
  have hwsubK : isSubset w K := hK.cardinal.1.1 w hwK
  have hKsubκ : isSubset K κ := hκ.cardinal.1.1 K hKκ
  have hwsubκ : isSubset w κ := fun i hi => hKsubκ i (hwsubK i hi)
  have hKs : groundIndexSize K := hK.cardinal.1.indexSize hw hwsubK
  have hκs : groundIndexSize κ := hκ.cardinal.1.indexSize hw hwsubκ
  have hne := ground_bad_cover_nonempty hw hbad
  by_cases hsmall : ∃ S, isSubset S F ∧ embeds S K ∧ covers P S
  · obtain ⟨S,hSF,hSK,hcover⟩ := hsmall
    obtain ⟨V,hV,hn⟩ := ground_cover_enumeration hK hP hne hSF hSK hcover hbad
    obtain ⟨_,_,R,hR⟩ := ground_cover_rank hK hw.indexSize (embeds.refl w) hV hw hB
      ht hX hP hcover (fun U hU => hop U (hSF U hU)) hn
    exact (hbound.no_rank hR).elim
  · obtain ⟨S,hSF,hSκ,hcover⟩ := ground_small_product_cover hw hκs hBκ
      (embeds.subset hwsubκ) ht hX hP hc hop
    have hbadK (E : M) (hEF : isSubset E F) (hEK : embeds E K) : ¬covers P E :=
      fun he => hsmall ⟨E,hEF,hEK,he⟩
    obtain ⟨V,hV,hn⟩ := ground_cover_enumeration hκ hP hne hSF hSκ hcover hbadK
    obtain ⟨_,_,R,hR⟩ := ground_cover_rank hκ hKs (embeds.subset hwsubK) hV hw hB
      ht hX hP hcover (fun U hU => hop U (hSF U hU)) hn
    exact ⟨R,hR⟩

theorem ground_subcovers_of_no_rank (hw : omegaSet w) (hK : groundHartogs w K)
    (hκ : groundHartogs K κ) (hB : baireSpace B w) (hBκ : embeds B κ)
    (hbound : groundSmallBounded B w K) (hn : ∀ R, ¬groundRankData R B w κ) :
    groundProductSubcovers w B := by
  intro X T P F ht hX hP hc hop
  by_contra he
  have hbad (E : M) (hEF : isSubset E F) (hEc : embeds E w) : ¬covers P E :=
    fun hcover => he ⟨E,hEF,hEc,hcover⟩
  obtain ⟨R,hR⟩ := ground_rank_from_cover hw hK hκ hB hBκ hbound ht hX hP hc hop hbad
  exact hn R hR

theorem ground_no_michael_of_no_rank (hw : omegaSet w) (hK : groundHartogs w K)
    (hκ : groundHartogs K κ) (hB : baireSpace B w) (hBκ : embeds B κ)
    (hbound : groundSmallBounded B w K) (hn : ∀ R, ¬groundRankData R B w κ) : noMichael M :=
  ground_noMichael_of_subcovers hw hB (ground_subcovers_of_no_rank hw hK hκ hB hBκ hbound hn)

end Michael.Internal
