module

public import Michael.Combinatorics.LaverRows
public import Michael.Forcing.Completion
public import Mathlib.Order.Disjointed

/-!
# Boolean forcing for finite names in the tree order

Concrete interpretation of Lemma 9.1 in the Boolean completion. The
slalom theorem allows arbitrary finite Boolean covers and specializes to
an external sequence of Boolean names for members of ground finite sets.
-/

@[expose] public section

open Set Filter
open BooleanValued BooleanValued.BVSet
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Ultra.Laver

variable {U : Ultrafilter Entry}

/-- Pure decision for a finite disjunction of Boolean values. -/
theorem pure_disjunction {ι : Type*} [Finite ι] (R : Laver U)
    (z : ι → Completion (Laver U)) (hz : Forces (value R) (⨆ i, z i)) :
    ∃ Q, Pure Q R ∧ ∃ i, Forces (value Q) (z i) := by
  obtain ⟨Q, hQ, i, hd⟩ := pure_decision R (fun T i => Forces (value T) (z i))
    (fun h ht => ht.mono (value_mono h)) (forces_iSup_iff.mp hz)
  exact ⟨Q, hQ, i, forces_iff_dense_below.mpr hd⟩

universe u

/-- Pure decision for a Boolean name in a checked finite set. -/
theorem pure_name {ι : Type u} [Finite ι] (R : Laver U) (c : ι → PSet.{u})
    (z : BVSet.{u,0} (Completion (Laver U)))
    (hz : Forces (value R) (z ∈ᴮ check (PSet.mk ι c))) :
    ∃ Q, Pure Q R ∧ ∃ i, Forces (value Q) (z =ᴮ check (c i)) := by
  simp only [check_mk, mem_mk, top_inf_eq] at hz
  exact pure_disjunction R _ hz

variable {F : ℕ → Type u} [∀ i, Finite (F i)]

/-- A Boolean presentation of the Laver property. The input covers need
not be disjoint. We first disjointify them inside the complete algebra. -/
theorem boolean_slalom (hU : HasProperties.{u} U) (R : Laver U)
    (z : ∀ i, F i → Completion (Laver U)) (hz : ∀ i, Forces (value R) (⨆ a, z i a))
    (w : B) (hw : ∀ i, 0 < w i) (ht : Tendsto w atTop atTop) :
    ∃ Q, Pure Q R ∧ ∃ H : ∀ i, Set (F i), (∀ i, (H i).ncard ≤ w i) ∧
      ∀ i, Forces (value Q) (⨆ a : H i, z i a.val) := by
  classical
  have split (i : ℕ) : ∃ f : F i → Completion (Laver U), f ≤ z i ∧
      (⨆ a, f a) = (⨆ a, z i a) ∧ ∀ a b, a ≠ b → Disjoint (f a) (f b) := by
    let := Fintype.ofFinite (F i)
    obtain ⟨f, hf, he, hd⟩ := Fintype.exists_disjointed_le (z i)
    exact ⟨f, hf, by simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos] using he,
      fun _ _ h => hd h⟩
  choose f hle heq hdis using split
  let D (i : ℕ) (S : Laver U) (a : F i) := Forces (value S) (f i a)
  have unique (i : ℕ) {S : Laver U} {a b : F i} (ha : D i S a) (hb : D i S b) : a = b := by
    by_contra hne
    exact value_ne_bot S (bot_unique ((le_inf ha hb).trans
      (disjoint_iff_inf_le.mp (hdis i a b hne))))
  have den (i : ℕ) : DenseBelow R (fun T => ∃ a, D i T a) := by
    have h : Forces (value R) (⨆ a, f i a) := by rw [heq i]; exact hz i
    exact forces_iSup_iff.mp h
  obtain ⟨Q, hQ, H, hc, hd⟩ := laver_slalom hU R D
    (fun _ {_ _ _} h h' => Forces.mono h' (value_mono h)) unique den w hw ht
  refine ⟨Q, hQ, H, hc, ?_⟩
  intro i
  apply forces_iSup_iff.mpr
  intro V hv
  obtain ⟨T, ht', a, ha, hf⟩ := hd i V hv
  exact ⟨T, ht', ⟨a, ha⟩, (show value T ≤ f i a from hf).trans (hle i a)⟩

/-- Lemma 9.1 for a sequence of Boolean names. Each finite ground set
is presented by a finite indexing type and its checked elements. -/
theorem laver_names (hU : HasProperties.{u} U) (R : Laver U)
    (c : ∀ i, F i → PSet.{u}) (z : ℕ → BVSet.{u,0} (Completion (Laver U)))
    (hz : ∀ i, Forces (value R) (z i ∈ᴮ check (PSet.mk (F i) (c i))))
    (w : B) (hw : ∀ i, 0 < w i) (ht : Tendsto w atTop atTop) :
    ∃ Q, Pure Q R ∧ ∃ H : ∀ i, Set (F i), (∀ i, (H i).ncard ≤ w i) ∧
      ∀ i, Forces (value Q)
        (z i ∈ᴮ check (PSet.mk ↥(H i) (fun a => c i a.val))) := by
  simp only [check_mk, mem_mk, top_inf_eq] at hz ⊢
  exact boolean_slalom hU R (fun i a => z i =ᴮ check (c i a)) hz w hw ht

/-- Boolean version of the uniform edge test. An edge determines the
finite alphabet. Successful values form a forced disjunction on every
retained edge of the final pure refinement. -/
theorem boolean_rows (hU : HasProperties U) (R : Laver U)
    (z : ∀ s e, Small s e → Completion (Laver U))
    (hz : ∀ s ∈ R.nodes, ∀ e (he : e :: s ∈ R.nodes),
      Forces (value (R.below _ he)) (⨆ u, z s e u)) :
    ∃ Q, Pure Q R ∧ ∃ a ∈ MonPlus, ∀ q ∈ BPlus, ∀ V ≤ Q, ∃ P, Pure P V ∧
      ∀ s ∈ P.nodes, ∀ e (he : e :: s ∈ P.nodes),
        Forces (value (P.below _ he))
          (⨆ u : {u : Small s e // passes s e u.val a q}, z s e u.val) := by
  let D (s : Node) (e : Entry) (T : Laver U) (u : Small s e) :=
    Forces (value T) (z s e u)
  obtain ⟨Q, hQ, a, ha, h⟩ := uniform_rows hU R D
    (fun _ _ {_ _ _} h h' => Forces.mono h' (value_mono h))
    (fun s hs e he => forces_iSup_iff.mp (hz s hs e he))
  refine ⟨Q, hQ, a, ha, ?_⟩
  intro q hq V hv
  obtain ⟨P, hp, hpass⟩ := h q hq V hv
  refine ⟨P, hp, ?_⟩
  intro s hs e he
  apply forces_iSup_iff.mpr
  intro S hS
  obtain ⟨T, ht, u, hd, hu⟩ := hpass s hs e he S hS
  exact ⟨T, ht, ⟨u, hu⟩, hd⟩

end Michael.Ultra.Laver
