module

public import Michael.Model.GroundStepNames

/-!
# The internal iteration with the lottery size test

The asserted formula on each prefix is interpreted on the actual names
of that prefix. The combinatorial requirements on the ultrafilter here
are exactly those of groundUltraPresentation.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {P R b K Q Z m α T κ L w W I : M}

def groundSumStepF : Code 9 :=
  exQ (checkedNameF 3 5 0 9 ⊓ groundForcesF groundProposedF 3 4 5 ![9,6,7,8])

def groundSumIteration (w K κ L T H R b : M) : Prop :=
  groundRules T κ L w ∧
    (∀ α t, graphAt T α t → ∃ S, groundRestriction S T α ∧
      groundRegularRecipe groundSumStepF ![K] K L w α S t) ∧
    groundHistories H κ L w ∧ groundHistoryOrder R H T κ ∧ groundBlank b κ ∧
    forcingOrder H R b

variable [M ⊨ ZFC.theory]

theorem realize_groundSumStep (ho : forcingOrder P R b) :
    groundIterandSpec groundSumStepF ![K] α T P R b Q Z m ↔
      groundForces P R groundProposedF b ![(ho.check K).val,Q,Z,m] := by
  simp only [groundIterandSpec,groundSumStepF,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_checkedName,realize_groundForces]
  have he (k : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![K] α) T) P) R) b) Q) Z) m) k ∘
      ![9,6,7,8] = ![k,Q,Z,m] := by funext j; fin_cases j <;> rfl
  simp only [he]
  constructor
  · rintro ⟨k,hk,h⟩
    obtain rfl := (show checkedName P b K k from hk).unique (ho.checked K)
    exact h
  · exact fun h => ⟨_,ho.checked K,h⟩

theorem groundIndexSystem.sum_iteration (h : groundIndexSystem w W K κ I L) :
    ∃ T H R b, groundSumIteration w K κ L T H R b := by
  obtain ⟨a,_,ha,_⟩ := h.size.1
  apply ground_regular_iteration h.second.cardinal.1 h.alphabet w groundSumStepF ![K]
  intro α _ T _ P R b _ _ _ ho
  obtain ⟨Q,Z,m,J,hq,hz,hj,hjK⟩ := ho.small_proposed (K := K) ⟨a,ha⟩
  exact ⟨Q,Z,m,J,(realize_groundSumStep ho).mpr hq,hz,hj,hjK⟩

omit [M ⊨ ZFC.theory] in
theorem ground_ch_sum_iteration (h : M ⊨ zfcCH) :
    ∃ w W K κ I L T H R b : M, groundIndexSystem w W K κ I L ∧
      groundSumIteration w K κ L T H R b := by
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp h).1
  obtain ⟨w,W,K,κ,I,L,hi⟩ := ground_ch_index_system h
  obtain ⟨T,H,R,b,ht⟩ := hi.sum_iteration
  exact ⟨w,W,K,κ,I,L,T,H,R,b,hi,ht⟩

theorem GroundGeneric.sum_step {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R b) (hz : groundRegularOrder P R Q Z m)
    (hs : groundIterandSpec groundSumStepF ![K] α T P R b Q Z m) :
    let q := hg.interpret ho.preorder ⟨Q,hz.1⟩
    let z := hg.interpret ho.preorder ⟨Z,hz.2.1⟩
    let t := hg.interpret ho.preorder ⟨m,hz.2.2.1⟩
    forcingOrder q z t ∧ embeds q (hg.embed ho K) ∧ separativeOn q z ∧
      groundSumChoice (hg.embed ho K) q z t := by
  let : hg.Extension ho.preorder ⊨ ZFC.theory := hg.zfc ho
  let v : Fin 4 → GroundName P := ![ho.check K,⟨Q,hz.1⟩,⟨Z,hz.2.1⟩,⟨m,hz.2.2.1⟩]
  have he : Subtype.val ∘ v = ![(ho.check K).val,Q,Z,m] := by
    funext j
    fin_cases j <;> rfl
  have h := (hg.truth ho.preorder groundProposedF v).mpr
    ⟨b,hg.top_mem ho,by rw [he]; exact (realize_groundSumStep ho).mp hs⟩
  simp only [groundProposedF,BoundedFormula.realize_inf,realize_forcingOrder,realize_embeds,
    realize_separativeOn,realize_groundSumChoice] at h
  exact h

end Michael.Internal
