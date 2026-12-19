module

public import Michael.Forcing.Completion
public import Mathlib.SetTheory.Cardinal.Regular

/-! Chain conditions, possible values, and preservation of ground cardinal sizes. -/

@[expose] public section

open Set Cardinal

namespace Michael.Forcing

open Completion

universe u

variable {P : Type u} [Preorder P] {κ : Cardinal.{u}}

def ChainCondition (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  ∀ A : Set P, A.Pairwise (fun p q => ¬ Compatible p q) → #A < κ

def BooleanChainCondition (C : Type u) [CompleteBooleanAlgebra C]
    (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u) (f : A → C),
    (∀ a,f a ≠ ⊥) → (∀ a b,a ≠ b → f a ⊓ f b = ⊥) → #A < κ

theorem ChainCondition.completion (h : ChainCondition P κ) :
    BooleanChainCondition (Completion P) κ := by
  intro A f hp hd
  choose p hpf using fun a => dense (hp a)
  have hi : Function.Injective p := by
    intro a b he
    by_contra hn
    have hbot : value (p a) ≤ ⊥ :=
      (le_inf (hpf a) (he ▸ hpf b)).trans_eq (hd a b hn)
    exact value_ne_bot _ (bot_unique hbot)
  have hh : (range p).Pairwise (fun x y => ¬ Compatible x y) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hn hc
    obtain ⟨q,hqa,hqb⟩ := hc
    have hne : a ≠ b := fun he => hn (congrArg p he)
    have hbot := (le_inf ((value_mono hqa).trans (hpf a))
      ((value_mono hqb).trans (hpf b))).trans_eq (hd a b hne)
    exact value_ne_bot q (bot_unique hbot)
  simpa only [Cardinal.mk_range_eq p hi] using h (range p) hh

theorem BooleanChainCondition.order (h : BooleanChainCondition (Completion P) κ) :
    ChainCondition P κ := by
  intro A hA
  refine h A (fun p => value p.val) (fun p => value_ne_bot p.val) ?_
  intro p q hpq
  by_contra hn
  exact hA p.property q.property (fun he => hpq (Subtype.ext he))
    (compatible_iff.mpr hn)

theorem chainCondition_iff_completion :
    ChainCondition P κ ↔ BooleanChainCondition (Completion P) κ :=
  ⟨ChainCondition.completion,BooleanChainCondition.order⟩

variable {C : Type u} [CompleteBooleanAlgebra C] {A I : Type u}

def possible (r : C) (f : A → C) : Set A := {a | r ⊓ f a ≠ ⊥}

theorem BooleanChainCondition.possible_card_lt (h : BooleanChainCondition C κ)
    (r : C) (f : A → C)
    (hd : ∀ a b,a ≠ b → r ⊓ f a ⊓ f b = ⊥) : #(possible r f) < κ := by
  refine h (possible r f) (fun a => r ⊓ f a.val) (fun a => a.property) ?_
  intro a b hab
  have hne : a.val ≠ b.val := fun he => hab (Subtype.ext he)
  calc
    (r ⊓ f a.val) ⊓ (r ⊓ f b.val) = r ⊓ f a.val ⊓ f b.val := by ac_rfl
    _ = ⊥ := hd a.val b.val hne

theorem possible_capture (r : C) (f : A → C) :
    r ⊓ (⨆ a,f a) ≤ ⨆ a : possible r f,f a.val := by
  classical
  rw [inf_iSup_eq]
  refine iSup_le fun a => ?_
  by_cases ha : r ⊓ f a = ⊥
  · rw [ha]
    exact bot_le
  · exact le_iSup_of_le (⟨a,ha⟩ : possible r f) inf_le_right

theorem possible_cover (r : C) (f : A → C) (ht : r ≤ ⨆ a,f a) :
    r ≤ ⨆ a : possible r f,f a.val := by
  simpa only [inf_eq_left.mpr ht] using possible_capture r f

def possibleRange (r : C) (f : I → A → C) : Set A := ⋃ i,possible r (f i)

theorem BooleanChainCondition.range_lt (h : BooleanChainCondition C κ)
    (hk : κ.IsRegular) (hI : #I < κ) (r : C) (f : I → A → C)
    (hd : ∀ i a b,a ≠ b → r ⊓ f i a ⊓ f i b = ⊥) :
    #(possibleRange r f) < κ :=
  (card_iUnion_lt_iff_forall_of_isRegular hk hI).mpr fun i => h.possible_card_lt r (f i) (hd i)

theorem BooleanChainCondition.range_le (h : BooleanChainCondition C κ)
    (r : C) (f : I → A → C)
    (hd : ∀ i a b,a ≠ b → r ⊓ f i a ⊓ f i b = ⊥) :
    #(possibleRange r f) ≤ #I * κ := by
  apply (mk_iUnion_le (fun i => possible r (f i))).trans
  gcongr
  exact ciSup_le' fun i => (h.possible_card_lt r (f i) (hd i)).le

theorem possibleRange_cover (r : C) (f : I → A → C)
    (ht : ∀ i,r ≤ ⨆ a,f i a) :
    ∀ i,r ≤ ⨆ a : possibleRange r f,f i a.val := by
  intro i
  apply (possible_cover r (f i) (ht i)).trans
  refine iSup_le fun a => ?_
  exact le_iSup_of_le (⟨a.val,mem_iUnion.mpr ⟨i,a.property⟩⟩ : possibleRange r f) le_rfl

theorem no_surjection_of_range_lt (r : C) (hr : r ≠ ⊥) (f : I → A → C)
    (hsmall : #(possibleRange r f) < #A) : ¬ ∀ a,r ≤ ⨆ i,f i a := by
  intro hs
  have hne : ∃ a,a ∉ possibleRange r f := by
    by_contra! ha
    have he : possibleRange r f = Set.univ := eq_univ_of_forall ha
    exact (lt_irrefl (#A)) (by simpa only [he,mk_univ] using hsmall)
  obtain ⟨a,ha⟩ := hne
  have hb : ∀ i,r ⊓ f i a = ⊥ := by
    intro i
    by_contra hi
    exact ha (mem_iUnion.mpr ⟨i,hi⟩)
  apply hr
  calc
    r = r ⊓ (⨆ i,f i a) := (inf_eq_left.mpr (hs a)).symm
    _ = ⊥ := by simp only [inf_iSup_eq,hb,iSup_bot]

theorem BooleanChainCondition.no_surjection (h : BooleanChainCondition C κ)
    (hk : κ.IsRegular) (hκ : κ ≤ #A) (hI : #I < #A)
    (r : C) (hr : r ≠ ⊥) (f : I → A → C)
    (hd : ∀ i a b,a ≠ b → r ⊓ f i a ⊓ f i b = ⊥) :
    ¬ ∀ a,r ≤ ⨆ i,f i a := by
  apply no_surjection_of_range_lt r hr f
  rcases eq_or_lt_of_le hκ with he | hlt
  · rw [← he] at hI ⊢
    exact h.range_lt hk hI r f hd
  · exact (h.range_le r f hd).trans_lt
      (mul_lt_of_lt (hk.aleph0_le.trans hκ) hI hlt)

end Michael.Forcing
