module

public import Michael.Iteration.Size
public import Michael.Forcing.CHDichotomy

/-!
# The continuum hypothesis in the internal language of every short stage

A family covering Baire space gives a family covering the powerset of
omega by reading the positions with digit one. The internal dichotomy
for this family yields exactly the sentence of Statement.lean in each
prime quotient, hence Boolean truth one.
-/

@[expose] public section

open Set Cardinal BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open Michael.Forcing Michael.Forcing.Completion Michael.First Michael.Internal

namespace Michael.Forcing

variable {C : Type} [CompleteBooleanAlgebra C]

theorem subsetValue_quotient (J : Order.Ideal C) [J.IsPrime] (X Y : BVSet.{0,0} C) :
    isSubset (quotientName J X) (quotientName J Y) ↔ subsetValue X Y ∉ J := by
  have he : truth (isSubsetF (0 : Fin 2) 1) (fun e : Empty => nomatch e) ![X,Y] =
      subsetValue X Y := by
    simp [isSubsetF,allQ,impQ,belongsF,truth_all,truth_imp,
      BoundedFormula.mem,truth_mem,evalTerm,subsetValue_eq_iInf_mem]
  have h := realize_iff_accepted J (isSubsetF (0 : Fin 2) 1)
    (fun e : Empty => nomatch e) ![X,Y]
  rw [he] at h
  simpa [realize_isSubset] using h

theorem powerset_quotient (J : Order.Ideal C) [J.IsPrime] (X : BVSet.{0,0} C) :
    powerSet (quotientName J (BVSet.powerset X)) (quotientName J X) := by
  intro Y
  obtain ⟨Y,rfl⟩ := quotientName_surjective J Y
  rw [belongs_quotientName,BVSet.mem_powerset,subsetValue_quotient]

end Michael.Forcing

namespace Michael.Iteration

variable {C : Type} [CompleteBooleanAlgebra C]

noncomputable def bitset (d : DigitName C) : BVSet.{0,0} C :=
  BVSet.mk ℕ (fun n => check (n : Ordinal.{0}).toPSet) (fun n => d.val n 1)

theorem agree_bitset (x y : DigitName C) :
    agreeDigits x y ≤ (bitset x =ᴮ bitset y) := by
  have hm (x y : DigitName C) (z : BVSet.{0,0} C) :
      agreeDigits x y ⊓ (z ∈ᴮ bitset x) ≤ (z ∈ᴮ bitset y) := by
    simp only [bitset,mem_mk,inf_iSup_eq,← inf_assoc]
    exact iSup_mono fun i => inf_le_inf (agreeDigits_left x y i 1) le_rfl
  have he : agreeDigits x y = agreeDigits y x :=
    iInf_congr fun _ => iSup_congr fun _ => inf_comm _ _
  rw [bvEq_eq_iInf_mem_iff]
  apply le_iInf
  intro z
  exact le_inf (le_himp_iff.mpr (hm x y z)) (he.le.trans (le_himp_iff.mpr (hm y x z)))

theorem indicator (u : ℕ → C) : ∃ d : DigitName C, ∀ i, d.val i 1 = u i := by
  let d (i n : ℕ) := if n = 1 then u i else if n = 0 then (u i)ᶜ else ⊥
  have h (i : ℕ) : Partition (d i) := by
    constructor
    · apply top_unique
      rw [← sup_compl_eq_top (x := u i)]
      exact sup_le (le_iSup_of_le 1 (by simp [d])) (le_iSup_of_le 0 (by simp [d]))
    · intro n m hne
      by_cases hn : n = 1
      · subst n
        by_cases hm : m = 0 <;> simp [d,hm,Ne.symm hne]
      by_cases hn' : n = 0
      · subst n
        by_cases hm : m = 1 <;> simp [d,hm,Ne.symm hne]
      simp [d,hn,hn']
  exact ⟨⟨d,h⟩,fun i => by simp [d]⟩

theorem subset_bitset (z : BVSet.{0,0} C) :
    ∃ d : DigitName C, (z ∈ᴮ BVSet.powerset BVSet.omega) ≤ (z =ᴮ bitset d) := by
  obtain ⟨d,hd⟩ := indicator (fun i : ℕ => check (i : Ordinal.{0}).toPSet ∈ᴮ z)
  refine ⟨d,?_⟩
  rw [BVSet.mem_powerset,bvEq_eq_iInf_mem_iff]
  apply le_iInf
  intro x
  have hw : subsetValue z BVSet.omega ⊓ (x ∈ᴮ z) ≤ (x ∈ᴮ BVSet.omega) := by
    rw [subsetValue_eq_iInf_mem]
    exact le_himp_iff.mp (iInf_le _ x)
  simp only [bitset,mem_mk,hd]
  apply le_inf
  · rw [le_himp_iff]
    apply (le_inf hw inf_le_right).trans
    rw [mem_omega_checked,iSup_inf_eq]
    exact iSup_mono fun i => le_inf (mem_congr_left _ _ _) inf_le_left
  · rw [le_himp_iff]
    apply inf_le_right.trans
    apply iSup_le
    intro i
    rw [inf_comm,bvEq_symm]
    exact mem_congr_left _ _ _

theorem powerset_cover {T : Type} (f : T → DigitName C)
    (hf : ∀ x, (⨆ i, agreeDigits x (f i)) = ⊤) (z : BVSet.{0,0} C) :
    (z ∈ᴮ BVSet.powerset BVSet.omega) ≤ ⨆ i, (z =ᴮ bitset (f i)) := by
  obtain ⟨d,hd⟩ := subset_bitset z
  apply hd.trans
  rw [← inf_top_eq (z =ᴮ bitset d), ← hf d, inf_iSup_eq]
  exact iSup_mono fun i => (inf_le_inf le_rfl (agree_bitset _ _)).trans (bvEq_trans _ _ _)

theorem quotient_CH_of_cover (f : OmegaOne → DigitName C)
    (hf : ∀ x, (⨆ i, agreeDigits x (f i)) = ⊤) (J : Order.Ideal C) [J.IsPrime] :
    continuumHypothesis (QuotModel J) := by
  refine ⟨_,_,omega_quotient J,powerset_quotient J BVSet.omega,?_⟩
  intro A _
  obtain ⟨A,rfl⟩ := quotientName_surjective J A
  exact Dichotomy.quotient A _ (fun i => bitset (f i)) (powerset_cover f hf) J

theorem CH_of_cover (f : OmegaOne → DigitName C)
    (hf : ∀ x, (⨆ i, agreeDigits x (f i)) = ⊤) :
    sentenceTruth.{0,0} (𝔹 := C) continuumHypothesisF = ⊤ := by
  apply top_unique
  apply (forces_iff_quotients _ _).mpr
  intro J _ _
  exact (realize_continuumHypothesis (QuotModel J)).mpr (quotient_CH_of_cover f hf J)

namespace Labels

variable {S : System Kappa} {R : Presentation S} {L : Type} (A : Labels R L)

include A in
theorem stage_CH (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : Separative (Condition S)) (hp : Proper (Condition S)) (β : Kappa) :
    sentenceTruth.{0,0} (𝔹 := Completion (Stage S (Iio β))) continuumHypothesisF = ⊤ := by
  obtain ⟨f,hf⟩ := A.omegaOne_cover ch hL hs hp β
  exact CH_of_cover f hf

end Labels
end Michael.Iteration
