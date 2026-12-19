module

public import Michael.Ultra.BooleanFilter
public import Michael.Combinatorics.BooleanEnvelopes

/-!
# Boolean cluster points for sequences of finite-alphabet names

An ultrafilter operator extending all tails on omega gives an anchor
without choosing an external subsequence. The alphabets may be locally
finite with no uniform finite ground bound.
-/

@[expose] public section

open Set

namespace Michael.Ultra.BooleanFilter

variable {C X E : Type} [CompleteBooleanAlgebra C]

theorem tails (C : Type) [CompleteBooleanAlgebra C] :
    ∃ U : BooleanFilter ℕ C, ∀ v : ℕ → C, (∃ k, ∀ n ≥ k, v n = ⊤) → U v = ⊤ := by
  let A := {v : ℕ → C | ∃ k, ∀ n ≥ k, v n = ⊤}
  have h : Base A := by
    refine ⟨⟨0,fun _ _ => rfl⟩,?_,?_⟩
    · rintro x ⟨k,hk⟩ y ⟨m,hm⟩
      refine ⟨max k m,fun n hn => ?_⟩
      rw [Pi.inf_apply,hk n ((le_max_left _ _).trans hn),hm n ((le_max_right _ _).trans hn),
        inf_top_eq]
    · rintro v ⟨k,hk⟩
      exact top_unique (le_iSup_of_le k (hk k le_rfl).ge)
  obtain ⟨B,hB,hM⟩ := h.maximal
  refine ⟨ofMaximal hM, fun x hx => top_unique ?_⟩
  apply le_iInf
  intro y
  exact (hM.1.inhabited _ (hM.1.meet _ y.property _ (hB hx))).ge

variable (U : BooleanFilter E C)

theorem finite_join (F : Finset X) (v : X → E → C) :
    U (fun e => ⨆ x ∈ F, v x e) = ⨆ x ∈ F, U (v x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using U.const ⊥
  | @insert x F _ ih =>
    simp only [Finset.iSup_insert]
    exact (U.join (v x) (fun e => ⨆ x ∈ F, v x e)).trans (congrArg _ ih)

theorem finite_meet (F : Finset X) (v : X → E → C) :
    U (fun e => ⨅ x ∈ F, v x e) = ⨅ x ∈ F, U (v x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using U.const ⊤
  | @insert x F _ ih =>
    simp only [Finset.iInf_insert]
    exact (U.meet (v x) (fun e => ⨅ x ∈ F, v x e)).trans (congrArg _ ih)

theorem finite_row {v : E → X → C} (hv : ∀ e, Partition (v e))
    {a : X → C} (ha : LocallyFiniteAlphabet a) (hs : ∀ e x, v e x ≤ a x) :
    Partition (fun x => U (fun e => v e x)) := by
  constructor
  · apply top_unique
    rw [← ha.2]
    apply iSup_le
    intro F
    apply le_trans _ (show (⨆ x ∈ F, U (fun e => v e x)) ≤ ⨆ x, U (fun e => v e x) from
      iSup_le fun x => iSup_le fun _ => le_iSup_of_le x le_rfl)
    rw [← U.finite_join F (fun x e => v e x)]
    have h (e : E) : finiteBound a F ≤ ⨆ x ∈ F, v e x := by
      rw [← inf_top_eq (finiteBound a F), ← (hv e).1,inf_iSup_eq]
      apply iSup_le
      intro x
      by_cases hx : x ∈ F
      · exact le_iSup_of_le x (le_iSup_of_le hx inf_le_right)
      · exact (inf_le_inf (finiteBound_le hx) (hs e x)).trans (compl_inf_eq_bot.le.trans bot_le)
    exact (U.const (finiteBound a F)).ge.trans (U.mono h)
  · intro x y hxy
    rw [← U.meet]
    exact (congrArg U (funext fun e => (hv e).2 x y hxy)).trans (U.const ⊥)

end Michael.Ultra.BooleanFilter

namespace Michael.Ultra.Cover

variable {X C : Type} [CompleteBooleanAlgebra C]

noncomputable def same (u v : X → C) : C := ⨆ x, u x ⊓ v x

theorem same_refl {u : X → C} (h : Partition u) : same u u = ⊤ := by
  simp only [same,inf_idem,h.1]

theorem same_comm (u v : X → C) : same u v = same v u :=
  iSup_congr fun _ => inf_comm _ _

theorem same_le {u : X → C} (hu : Partition u) (v : X → C) (x : X) :
    same u v ⊓ u x ≤ v x := by
  rw [same,iSup_inf_eq]
  apply iSup_le
  intro y
  by_cases h : y = x
  · subst y
    exact inf_le_left.trans inf_le_right
  · exact (inf_le_inf inf_le_left le_rfl).trans ((hu.2 y x h).le.trans bot_le)

theorem same_trans (u : X → C) {v : X → C} (hv : Partition v) (w : X → C) :
    same u v ⊓ same v w ≤ same u w := by
  rw [same,iSup_inf_eq]
  refine iSup_le fun x => le_iSup_of_le x (le_inf (inf_le_left.trans inf_le_left) ?_)
  exact ((inf_comm _ _).le.trans (inf_le_inf le_rfl inf_le_right)).trans (same_le hv w x)

abbrev Color (X C : Type) := ℕ → X → C

structure Valid (A u : Color X C) : Prop where
  part : ∀ i, Partition (u i)
  sub : ∀ i x, u i x ≤ A i x

theorem cluster (A : Color X C) (hA : ∀ i, LocallyFiniteAlphabet (A i))
    (u : ℕ → Color X C) (hu : ∀ n, Valid A (u n)) :
    ∃ v : Color X C, Valid A v ∧ ∀ k m : ℕ,
      (⨆ n ≥ k, ⨅ i < m, same (v i) (u n i)) = ⊤ := by
  obtain ⟨U,hU⟩ := BooleanFilter.tails C
  let v : Color X C := fun i x => U (fun n => u n i x)
  have hv : Valid A v := ⟨fun i => U.finite_row (v := fun n => u n i)
    (fun n => (hu n).part i) (hA i) (fun n => (hu n).sub i),
    fun i x => (U.mono (show (fun n => u n i x) ≤ fun _ => A i x from
      fun n => (hu n).sub i x)).trans_eq (U.const _)⟩
  have he (i : ℕ) : U (fun n => same (v i) (u n i)) = ⊤ := by
    apply top_unique
    rw [← (hv.part i).1]
    apply iSup_le
    intro x
    have hx : v i x ⊓ U (fun n => u n i x) ≤ U (fun n => same (v i) (u n i)) :=
      U.local_mono fun n => le_iSup_of_le x le_rfl
    exact (inf_idem (a := v i x)).ge.trans hx
  refine ⟨v,hv,fun k m => ?_⟩
  let f := fun n => ⨅ i < m, same (v i) (u n i)
  have hf : U f = ⊤ := by
    simpa only [Finset.mem_range,he,iInf_top] using
      U.finite_meet (Finset.range m) (fun i n => same (v i) (u n i))
  let d := fun n : ℕ => ⨆ _ : k ≤ n, (⊤ : C)
  have hd : U d = ⊤ := hU d ⟨k,fun n hn => top_unique (le_iSup_of_le hn le_rfl)⟩
  apply top_unique
  calc
    (⊤ : C) = U (d ⊓ f) := by rw [U.meet,hd,hf,inf_top_eq]
    _ ≤ U (fun _ => ⨆ n ≥ k, f n) := by
      apply U.mono
      intro n
      rw [Pi.inf_apply]
      unfold d
      rw [iSup_inf_eq]
      exact iSup_le fun hn => le_iSup_of_le n (le_iSup_of_le hn inf_le_right)
    _ = _ := U.const _

end Michael.Ultra.Cover
