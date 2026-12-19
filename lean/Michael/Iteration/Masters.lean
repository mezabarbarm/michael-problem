module

public import Michael.Iteration.Factor
public import Michael.Forcing.Skolem

/-!
# Projection of masters and countable covering

Countable covering is proved for sequences of possibly overlapping Boolean
covers. For checked names this gives an actual countable ground set of
possible values below one common strengthening. No collapse by a countable
enumeration of a ground uncountable set is possible for a proper order.
-/

@[expose] public section

open Set BooleanValued BooleanValued.BVSet

namespace Michael.Forcing

open Completion External

universe u v

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
variable {M : Set P} {E : Set (Set P)} {p : P}

theorem Master.project (h : Master M E p) (π : Projection P Q)
    {N : Set Q} {F : Set (Set Q)} (hm : ∀ x ∈ M, π x ∈ N)
    (he : ∀ D ∈ F, π ⁻¹' D ∈ E) : Master N F (π p) := by
  intro D hd hD q hq
  obtain ⟨r, hr, heq⟩ := π.lift p q hq
  obtain ⟨d, hd', s, hsr, hsd⟩ := h _ (he D hd) (π.preimage_dense hD) r hr
  exact ⟨π d, ⟨hd'.1, hm d hd'.2⟩, π s, (π.mono hsr).trans_eq heq, π.mono hsd⟩

theorem Master.project_image (h : Master M E p) (π : Projection P Q) :
    Master (π '' M) {D | π ⁻¹' D ∈ E} (π p) :=
  h.project π (fun _ hx => mem_image_of_mem _ hx) (fun _ hd => hd)

/-- Only the dense deciding test and the corresponding choice of labels
are needed from the model. The labels may range over any ground type. -/
theorem Master.capture {A : Type*} (h : Master M E p) (f : A → Completion P)
    (he : joinTest f ∈ E) {X : Set A}
    (hx : ∀ d ∈ M, (∃ i, value d ≤ f i) → ∃ i ∈ X, value d ≤ f i)
    (hp : value p ≤ ⨆ i, f i) : value p ≤ ⨆ i : X, f i.val := by
  apply forces_iSup_iff.mpr
  intro q hq
  obtain ⟨d, hd, r, hrq, hrd⟩ := h _ he (dense_joinTest f) q hq
  rcases hd.1 with hn | hy
  · have h1 := (value_mono (hrq.trans hq)).trans hp
    have h2 := (value_mono hrd).trans hn
    exact (value_ne_bot _ (bot_unique ((le_inf h1 h2).trans_eq inf_compl_eq_bot))).elim
  · obtain ⟨i, hi, hdi⟩ := hx d hd.2 hy
    exact ⟨r, hrq, ⟨i, hi⟩, (value_mono hrd).trans hdi⟩

theorem Master.countable_cover {A : Type*} (h : Master M E p) (hm : M.Countable)
    (f : A → Completion P) (he : joinTest f ∈ E) (hp : value p ≤ ⨆ i, f i) :
    ∃ X : Set A, X.Countable ∧ value p ≤ ⨆ i : X, f i.val := by
  let J := {d : P | d ∈ M ∧ ∃ i, value d ≤ f i}
  have hj : J.Countable := hm.mono fun _ hd => hd.1
  let _ := hj.to_subtype
  let choice (d : J) := Classical.choose d.property.2
  refine ⟨range choice, countable_range _, h.capture f he ?_ hp⟩
  intro d hd hde
  let j : J := ⟨d, hd, hde⟩
  exact ⟨choice j, mem_range_self _, Classical.choose_spec j.property.2⟩

theorem Proper.countable_cover {A : Type*} (h : Proper P) (p : P)
    (f : ℕ → A → Completion P) (hp : ∀ n, value p ≤ ⨆ i, f n i) :
    ∃ q ≤ p, ∃ X : Set A, X.Countable ∧ ∀ n, value q ≤ ⨆ i : X, f n i.val := by
  obtain ⟨F, hF⟩ := h
  let E := range fun n => joinTest (f n)
  have he : E.Countable := countable_range _
  obtain ⟨M, hpm, hm, hc⟩ := skolemHull F (countable_singleton p) he
  obtain ⟨q, hq, hmaster⟩ := hF M E hm he hc p (hpm (mem_singleton _))
  choose X hX hcov using fun n => hmaster.countable_cover hm (f n)
    (show joinTest (f n) ∈ E from mem_range_self n) ((value_mono hq).trans (hp n))
  refine ⟨q, hq, ⋃ n, X n, countable_iUnion hX, fun n => (hcov n).trans ?_⟩
  exact iSup_le fun i => le_iSup_of_le (⟨i.val, mem_iUnion.mpr ⟨n, i.property⟩⟩ :
    ↥(⋃ n, X n)) le_rfl

/-- An external sequence of names for ground objects has a single
countable set of possible values after strengthening. -/
theorem Proper.cover_names {A : Type v} (h : Proper P) (p : P) (a : A → PSet.{v})
    (z : ℕ → BVSet.{v,u} (Completion P))
    (hp : ∀ n, Forces (value p) (z n ∈ᴮ check (PSet.mk A a))) :
    ∃ q ≤ p, ∃ X : Set A, X.Countable ∧
      ∀ n, Forces (value q) (z n ∈ᴮ check (PSet.mk X fun i => a i.val)) := by
  simp only [check_mk, mem_mk, top_inf_eq] at hp ⊢
  exact h.countable_cover p (fun n i => z n =ᴮ check (a i)) hp

/-- A countable family of ground-valued names with incompatible distinct
labels cannot enumerate an uncountable ground type. -/
theorem Proper.no_countable_enumeration {A : Type*} [Uncountable A]
    (h : Proper P) (p : P) (f : ℕ → A → Completion P)
    (ht : ∀ n, value p ≤ ⨆ i, f n i)
    (hd : ∀ n i j, i ≠ j → f n i ⊓ f n j = ⊥) :
    ¬ ∀ i, value p ≤ ⨆ n, f n i := by
  intro hs
  obtain ⟨q, hq, X, hc, hcov⟩ := h.countable_cover p f ht
  have hn : ¬ ∀ i, i ∈ X := fun h => not_countable_univ (hc.mono (fun i _ => h i))
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hqi := (value_mono hq).trans (hs i)
  have hbot : value q ⊓ (⨆ n, f n i) = ⊥ := by
    rw [inf_iSup_eq, iSup_eq_bot]
    intro n
    apply bot_unique
    apply le_trans (inf_le_inf (hcov n) le_rfl)
    rw [iSup_inf_eq]
    exact iSup_le fun j => (hd n j.val i (fun he => hi (he ▸ j.property))).le
  rw [inf_eq_left.mpr hqi] at hbot
  exact value_ne_bot q hbot

end Michael.Forcing
