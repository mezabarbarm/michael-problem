module

public import Michael.Forcing.GroundLotteryProper
public import Michael.Model.GroundSumIteration
public import Michael.First.GroundLabelPreservation
public import Michael.Forcing.GroundRealCapture

/-!
# Each named stage is forced to be proper

Both alternatives in the stage specification work. No continuum bound
or properness of the iteration is used in the argument.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {P R b w K Q Z m α T : M}

def groundProperOrderF : Code 2 :=
  exQ (omegaSetF 2 ⊓ groundProperF 0 1 2)

def groundSumProperSentence : language.Sentence :=
  allQ (allQ (allQ (allQ (impQ groundProposedF
    (exQ (omegaSetF 4 ⊓ groundProperF 1 2 4))))))

variable [M ⊨ ZFC.theory]

theorem groundSum.proper (h : groundSum w Q Z m) (hw : omegaSet w) : groundProper Q Z w := by
  obtain ⟨D,P,⟨_,_,X,R,hd⟩,⟨_,_,_,S,t,_,hp⟩,I,F,hi,hf,hl⟩ := h
  obtain ⟨ho,_,hc⟩ := hp.laws hw
  refine hl.proper hw hp.2.2.2.2.2.2.1 hd.2.2 (hc.proper hw ho.preorder) hd.proper ?_ ?_
  · intro i A ha
    exact ((hf.2 i (hf.1.domain ha) A).mp ha).imp And.right And.right
  · obtain ⟨i,_,he⟩ := hw.1.1
    have hI := (hi i).mpr (.inl he)
    exact ⟨i,P,t,(hf.2 i hI P).mpr (.inl ⟨he,rfl⟩),ho.2.2.2.1⟩

theorem groundSumChoice.proper (h : groundSumChoice K Q Z m) (hw : omegaSet w)
    (ho : forcingOrder Q Z m) : groundProper Q Z w := by
  obtain ⟨u,W,hu,_,h⟩ := h
  obtain rfl : u = w := extensionality fun a => ⟨hu.2 w hw.1 a,hw.2 u hu.1 a⟩
  rcases h with ⟨_,h⟩|⟨_,h⟩
  · exact h.proper hu
  apply groundChainBound.proper _ hu ho.preorder
  intro D hd
  obtain ⟨y,hy,_⟩ := hu.1.1
  exact hu.indexSize.adjoin (x := m) (embeds.subset (hu.transitive _ hy))
    (fun x hx => .inr ((h x).mp (hd.1 _ hx)))

theorem ground_sum_proper_sentence (M : Type u) [language.Structure M] [M ⊨ ZFC.theory] :
    M ⊨ groundSumProperSentence := by
  change BoundedFormula.Realize groundSumProperSentence (default : Empty → M) default
  simp only [groundSumProperSentence,groundProposedF,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_forcingOrder,realize_embeds,realize_separativeOn,
    realize_groundSumChoice,realize_omegaSet,realize_groundProper]
  rintro K Q Z m ⟨ho,_,_,h⟩
  obtain ⟨w,hw⟩ := ground_omega M
  exact ⟨w,hw,(show groundSumChoice K Q Z m from h).proper hw ho⟩

theorem groundIterandSpec.forces_proper (h : groundIterandSpec groundSumStepF ![K] α T P R b Q Z m)
    (ho : forcingOrder P R b) (hz : groundRegularOrder P R Q Z m) :
    groundForces P R groundProperOrderF b ![Q,Z] := by
  have hb := ho.2.2.2.1
  have hf := ho.forces_of_models hb groundSumProperSentence
    (fun N _ hn => @ground_sum_proper_sentence N _ hn)
  have h' := ((((hf.2 _ (ho.check K).property).2 Q hz.1).2 Z hz.2.1).2 m hz.2.2.1).2
    b hb (ho.1 b hb)
  have hv : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M)
      (ho.check K).val) Q) Z) m = ![(ho.check K).val,Q,Z,m] := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at h'
  have he := h' ((realize_groundSumStep ho).mp h)
  exact he

theorem GroundGeneric.sum_step_proper {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R b) (hz : groundRegularOrder P R Q Z m)
    (h : groundIterandSpec groundSumStepF ![K] α T P R b Q Z m) (hw : omegaSet w) :
    groundProper (hg.interpret ho.preorder ⟨Q,hz.1⟩)
      (hg.interpret ho.preorder ⟨Z,hz.2.1⟩) (hg.embed ho w) := by
  let _ := hg.zfc ho
  obtain ⟨ho',_,_,hc⟩ := hg.sum_step ho hz h
  exact hc.proper (hg.embed_omega ho hw) ho'

end Michael.Internal
