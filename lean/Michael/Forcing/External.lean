module

public import Michael.Forcing.Generic
public import Mathlib.Order.PFilter

/-!
# External filters for a specified family of dense sets

The family of dense sets is a parameter. Its external countability suffices
for Rasiowa–Sikorski. There is no assertion of countability for all dense
sets of a nontrivial forcing in the ambient universe.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet Order OrderDual

namespace Michael.Forcing.External

open Completion

universe u

variable {P : Type u} [Preorder P]

def Dense (D : Set P) : Prop := ∀ p, ∃ d ∈ D, d ≤ p

def Meets (G : PFilter P) (D : Set P) : Prop := ∃ d ∈ D, d ∈ G

def GenericFor (G : PFilter P) (sets : Set (Set P)) : Prop :=
  ∀ D ∈ sets, Dense D → Meets G D

/-- Rasiowa–Sikorski with the forcing convention that extensions are smaller. -/
theorem exists_generic (p : P) {sets : Set (Set P)} (hc : sets.Countable) :
    ∃ G : PFilter P, p ∈ G ∧ GenericFor G sets := by
  let J := {D : Set P // D ∈ sets ∧ Dense D}
  have hJ : Countable J := (hc.mono (show {D | D ∈ sets ∧ Dense D} ⊆ sets from
    fun _ h => h.1)).to_subtype
  let := Encodable.ofCountable J
  let family : J → Order.Cofinal Pᵒᵈ := fun D =>
    ⟨ofDual ⁻¹' D.val, fun x => D.property.2 x⟩
  refine ⟨⟨Order.idealOfCofinals (toDual p) family⟩,
    Order.mem_idealOfCofinals (toDual p) family, ?_⟩
  intro D hd hD
  exact Order.cofinal_meets_idealOfCofinals (toDual p) family ⟨D, hd, hD⟩

/-- Boolean values witnessed by actual members of the external filter. -/
def Accept (G : PFilter P) (a : Completion P) : Prop := ∃ p ∈ G, value p ≤ a

variable {G : PFilter P} {a b : Completion P}

theorem Accept.mono (ha : Accept G a) (hab : a ≤ b) : Accept G b := by
  obtain ⟨p, hp, h⟩ := ha
  exact ⟨p, hp, h.trans hab⟩

theorem accept_top (G : PFilter P) : Accept G ⊤ := by
  obtain ⟨p, hp⟩ := G.nonempty
  exact ⟨p, hp, le_top⟩

theorem reject_bot (G : PFilter P) : ¬ Accept G ⊥ := by
  rintro ⟨p, _, hp⟩
  exact value_ne_bot p (bot_unique hp)

theorem accept_inf : Accept G (a ⊓ b) ↔ Accept G a ∧ Accept G b := by
  constructor
  · exact fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩
  · rintro ⟨⟨p, hp, hpa⟩, ⟨q, hq, hqb⟩⟩
    obtain ⟨r, hr, hrp, hrq⟩ := G.directed p hp q hq
    exact ⟨r, hr, le_inf ((value_mono hrp).trans hpa) ((value_mono hrq).trans hqb)⟩

theorem Accept.not_compl (ha : Accept G a) : ¬ Accept G aᶜ := by
  intro h
  have hf := accept_inf.mpr ⟨ha, h⟩
  rw [inf_compl_eq_bot] at hf
  exact reject_bot G hf

/-- A dense family deciding a join with a specific index in the positive case. -/
def joinTest {ι : Sort*} (f : ι → Completion P) : Set P :=
  {p | value p ≤ (⨆ i, f i)ᶜ ∨ ∃ i, value p ≤ f i}

theorem dense_joinTest {ι : Sort*} (f : ι → Completion P) : Dense (joinTest f) := by
  intro p
  obtain ⟨q, hq, h | h⟩ := decide p (⨆ i, f i)
  · obtain ⟨r, hr, i, hi⟩ := forces_iSup_iff.mp h q le_rfl
    exact ⟨r, Or.inr ⟨i, hi⟩, hr.trans hq⟩
  · exact ⟨q, Or.inl h, hq⟩

theorem accept_iSup {ι : Sort*} {f : ι → Completion P} (hm : Meets G (joinTest f)) :
    Accept G (⨆ i, f i) ↔ ∃ i, Accept G (f i) := by
  constructor
  · intro h
    obtain ⟨p, hp, hg⟩ := hm
    rcases hp with hn | ⟨i, hi⟩
    · exact (h.not_compl ⟨p, hg, hn⟩).elim
    · exact ⟨i, p, hg, hi⟩
  · rintro ⟨i, h⟩
    exact h.mono (le_iSup f i)

/-- A single test for the possible counterexamples suffices for a
universally quantified implication. -/
theorem accept_forall_imp {ι : Sort*} {w f : ι → Completion P}
    (hm : Meets G (joinTest (fun i => w i ⊓ (f i)ᶜ))) :
    Accept G (⨅ i, w i ⇨ f i) ↔ ∀ i, Accept G (w i) → Accept G (f i) := by
  constructor
  · intro h i hi
    exact (accept_inf.mpr ⟨h.mono (iInf_le _ i), hi⟩).mono himp_inf_le
  · intro h
    obtain ⟨p, hp, hg⟩ := hm
    rcases hp with hn | ⟨i, hi⟩
    · refine ⟨p, hg, ?_⟩
      simpa only [compl_iSup, compl_inf, compl_compl, himp_eq, sup_comm] using hn
    · have hi' := accept_inf.mp (show Accept G (w i ⊓ (f i)ᶜ) from ⟨p, hg, hi⟩)
      exact ((h i hi'.1).not_compl hi'.2).elim

end Michael.Forcing.External
