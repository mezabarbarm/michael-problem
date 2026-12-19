module

public import Michael.Forcing.ChainCondition

/-! Finite families of names are simultaneously decided below a positive region. -/

@[expose] public section

open Set Cardinal

namespace Michael.Forcing

variable {C I A : Type*} [CompleteBooleanAlgebra C]

theorem exists_positive_choice (r : C) (hr : r ≠ ⊥) (f : A → C)
    (ht : r ≤ ⨆ a,f a) : ∃ a,r ⊓ f a ≠ ⊥ := by
  by_contra! hn
  apply hr
  calc
    r = r ⊓ (⨆ a,f a) := (inf_eq_left.mpr ht).symm
    _ = ⊥ := by simp only [inf_iSup_eq,hn,iSup_bot]

theorem finite_decisions (r : C) (hr : r ≠ ⊥) (f : I → A → C)
    (ht : ∀ i,r ≤ ⨆ a,f i a) (s : Finset I) :
    ∃ q : C,q ≠ ⊥ ∧ q ≤ r ∧ ∀ i ∈ s,∃ a,q ≤ f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨r,hr,le_rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q,hq,hqr,hqs⟩ := ih
    obtain ⟨a,ha⟩ := exists_positive_choice q hq (f i) (hqr.trans (ht i))
    refine ⟨q ⊓ f i a,ha,inf_le_left.trans hqr,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨a,inf_le_right⟩
    · obtain ⟨b,hb⟩ := hqs j hj
      exact ⟨b,inf_le_left.trans hb⟩

theorem finite_function_decision [Finite I]
    (r : C) (hr : r ≠ ⊥) (f : I → A → C) (ht : ∀ i,r ≤ ⨆ a,f i a) :
    ∃ q : C,q ≠ ⊥ ∧ q ≤ r ∧ ∃ g : I → A,∀ i,q ≤ f i (g i) := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨q,hq,hqr,hqs⟩ := finite_decisions r hr f ht Finset.univ
  choose g hg using fun i => hqs i (Finset.mem_univ i)
  exact ⟨q,hq,hqr,g,hg⟩

universe u

theorem finite_no_surjection {I A : Type u} [Finite I]
    (hI : #I < #A) (r : C) (hr : r ≠ ⊥) (f : I → A → C)
    (ht : ∀ i,r ≤ ⨆ a,f i a)
    (hd : ∀ i a b,a ≠ b → r ⊓ f i a ⊓ f i b = ⊥) :
    ¬ ∀ a,r ≤ ⨆ i,f i a := by
  intro hs
  obtain ⟨q,hq,hqr,g,hg⟩ := finite_function_decision r hr f ht
  have hne : ∃ a,a ∉ range g := by
    by_contra! hn
    have he : range g = Set.univ := eq_univ_of_forall hn
    have hsmall := (Cardinal.mk_range_le (f := g)).trans_lt hI
    rw [he,mk_univ] at hsmall
    exact (lt_irrefl (#A)) hsmall
  obtain ⟨a,ha⟩ := hne
  have hz (i : I) : q ⊓ f i a = ⊥ := by
    have hgi : g i ≠ a := fun he => ha ⟨i,he⟩
    exact bot_unique ((inf_le_inf (le_inf hqr (hg i)) le_rfl).trans_eq (hd i (g i) a hgi))
  apply hq
  calc
    q = q ⊓ (⨆ i,f i a) := (inf_eq_left.mpr (hqr.trans (hs a))).symm
    _ = ⊥ := by simp only [inf_iSup_eq,hz,iSup_bot]

end Michael.Forcing
