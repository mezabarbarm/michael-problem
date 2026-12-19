module

public import Michael.Iteration.CH
public import Mathlib.ModelTheory.Satisfiability

/-! # A Boolean model of the exact CH sentence used by the ground construction

Conditions are countable partial maps from ω₁ to Baire space. Each
Boolean real can be decided entirely below a stronger condition, after
which one fresh slot suffices. The argument takes place in Lean's
ambient universes. It does not assert a derivation of Con(ZFC) in ZFC.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set BooleanValued.SetTheory
open _root_.FirstOrder.Language
open Michael.Forcing Michael.Forcing.Completion Michael.First Michael.Iteration
namespace Michael.CollapseCH

structure Cond where
  dom : Set OmegaOne
  small : dom.Countable
  read : OmegaOne → ℕ → ℕ

instance : Nonempty Cond := ⟨⟨∅,countable_empty,fun _ _ => 0⟩⟩

instance : Preorder Cond where
  le p q := ∀ a ∈ q.dom, a ∈ p.dom ∧ p.read a = q.read a
  le_refl p _ ha := ⟨ha,rfl⟩
  le_trans _ _ _ hp hq a ha :=
    ⟨(hp a (hq a ha).1).1,(hp a (hq a ha).1).2.trans (hq a ha).2⟩

theorem assign (p : Cond) (a : OmegaOne) (h : a ∉ p.dom) (f : ℕ → ℕ) :
    ∃ q ≤ p, a ∈ q.dom ∧ q.read a = f := by
  classical
  refine ⟨⟨insert a p.dom,p.small.insert a,Function.update p.read a f⟩,?_,
    mem_insert _ _,Function.update_self ..⟩
  intro b hb
  exact ⟨mem_insert_of_mem _ hb,Function.update_of_ne (show b ≠ a from
    fun e => h (e ▸ hb)) _ _⟩

theorem lower_bound (c : ℕ → Cond) (hc : Antitone c) : ∃ p, ∀ i, p ≤ c i := by
  classical
  let S := ⋃ i, (c i).dom
  have hd : ∀ a, ∃ i : ℕ, a ∈ S → a ∈ (c i).dom := by
    intro a
    by_cases h : a ∈ S
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun ha => (h ha).elim⟩
  choose d hd using hd
  refine ⟨⟨S,countable_iUnion (fun i => (c i).small),fun a => (c (d a)).read a⟩,?_⟩
  intro i a ha
  have hS : a ∈ S := mem_iUnion.mpr ⟨i,ha⟩
  refine ⟨hS,?_⟩
  rcases le_total i (d a) with he|he
  · exact (hc he a ha).2
  · exact (hc he a (hd a hS)).2.symm

abbrev Algebra := Completion Cond

theorem decide_all (p : Cond) (x : DigitName Algebra) :
    ∃ q ≤ p, ∃ f : ℕ → ℕ, ∀ i, value q ≤ x.val i (f i) := by
  have step (i : ℕ) (r : Cond) : ∃ s ≤ r, ∃ n, value s ≤ x.val i n := by
    have h : Forces (value r) (⨆ n, x.val i n) := le_top.trans_eq (x.property i).1.symm
    exact forces_iSup_iff.mp h r le_rfl
  choose g hg f hf using step
  let c : ℕ → Cond := Nat.rec p g
  have hc : Antitone c := antitone_nat_of_succ_le fun i => hg i (c i)
  obtain ⟨q,hq⟩ := lower_bound c hc
  exact ⟨q,hq 0,fun i => f i (c i),fun i => (value_mono (hq (i+1))).trans (hf i (c i))⟩

noncomputable def digit (a : OmegaOne) (i n : ℕ) : Algebra :=
  ⨆ p : {p : Cond // a ∈ p.dom ∧ p.read a i = n}, value p.val

theorem digit_ge {p : Cond} {a : OmegaOne} {i n : ℕ} (ha : a ∈ p.dom)
    (he : p.read a i = n) : value p ≤ digit a i n :=
  le_iSup (fun q : {q : Cond // a ∈ q.dom ∧ q.read a i = n} => value q.val) ⟨p,ha,he⟩

theorem digit_partition (a : OmegaOne) (i : ℕ) : Partition (digit a i) := by
  constructor
  · apply Completion.eq_top_iff.mpr
    intro p
    apply Completion.le_iff_dense.mpr
    intro q _
    by_cases h : a ∈ q.dom
    · exact ⟨q,le_rfl,le_iSup_of_le (q.read a i) (digit_ge h rfl)⟩
    obtain ⟨r,hr,ha,_⟩ := assign q a h (fun _ => 0)
    exact ⟨r,hr,le_iSup_of_le (r.read a i) (digit_ge ha rfl)⟩
  · intro j k hjk
    apply bot_unique
    unfold digit
    rw [iSup_inf_eq]
    apply iSup_le
    intro p
    rw [inf_iSup_eq]
    apply iSup_le
    intro q
    by_contra hn
    obtain ⟨r,hrp,hrq⟩ := compatible_iff.mpr (fun e => hn e.le)
    apply hjk
    exact p.property.2.symm.trans ((congrFun (hrp a p.property.1).2.symm i).trans
      ((congrFun (hrq a q.property.1).2 i).trans q.property.2))

noncomputable def family (a : OmegaOne) : DigitName Algebra :=
  ⟨digit a,digit_partition a⟩

theorem cover (x : DigitName Algebra) : (⨆ a, agreeDigits x (family a)) = ⊤ := by
  apply Completion.eq_top_iff.mpr
  intro p
  apply Completion.le_iff_dense.mpr
  intro q _
  obtain ⟨r,hr,f,hf⟩ := decide_all q x
  obtain ⟨a,ha⟩ := countableBounds_omegaOne r.dom r.small
  obtain ⟨s,hs,hsa,he⟩ := assign r a (fun h => lt_irrefl _ (ha a h)) f
  refine ⟨s,hs.trans hr,le_iSup_of_le a ?_⟩
  apply le_iInf
  intro i
  exact le_iSup_of_le (f i) (le_inf ((value_mono hs).trans (hf i))
    (digit_ge hsa (congrFun he i)))

end Michael.CollapseCH

namespace Michael.Internal

/-- A model in Lean, without an assumption of ambient CH. -/
theorem zfcCH_satisfiable : zfcCH.IsSatisfiable := by
  obtain ⟨J,hJ,_⟩ := exists_prime_of_pos (show (⊤ : CollapseCH.Algebra) ≠ ⊥ from top_ne_bot)
  let : J.IsPrime := hJ
  let : QuotModel J ⊨ zfcCH := (model_zfcCH_iff _).mpr
    ⟨quotient_zfc J,quotient_CH_of_cover CollapseCH.family CollapseCH.cover J⟩
  exact Theory.Model.isSatisfiable (QuotModel J)

end Michael.Internal

