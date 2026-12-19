module

public import Michael.Forcing.GroundRankPacketCuts
public import Michael.Forcing.GroundValueGraphs

/-! # Names for the localized rank tables inside an initial segment -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundRankTableName (P R t Q S q F X w Y N O b z : M) : Prop :=
  ∃ A D a d, groundNameFamilyTransfer P R t Q S q F X Y N A ∧
    groundNameFamilyTransfer P R t Q S q F b Y O D ∧
    groundFamilyEvaluation Q S q Y A a ∧ groundFamilyEvaluation Q S q Y D d ∧
    groundValueGraphName Q S q w a d z

def groundRankTableNameF (P R t Q S q F X w Y N O b z : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc
  let A := (Fin.last n).castSucc.castSucc.castSucc
  let D := (Fin.last (n+1)).castSucc.castSucc
  let a := (Fin.last (n+2)).castSucc
  let d := Fin.last (n+3)
  exQ (exQ (exQ (exQ
    (groundNameFamilyTransferF (l P) (l R) (l t) (l Q) (l S) (l q) (l F) (l X) (l Y) (l N) A ⊓
    (groundNameFamilyTransferF (l P) (l R) (l t) (l Q) (l S) (l q) (l F) (l b) (l Y) (l O) D ⊓
    (groundFamilyEvaluationF (l Q) (l S) (l q) (l Y) A a ⊓
    (groundFamilyEvaluationF (l Q) (l S) (l q) (l Y) D d ⊓
      groundValueGraphNameF (l Q) (l S) (l q) (l w) a d (l z))))))))

theorem realize_groundRankTableName (P R t Q S q F X w Y N O b z : Fin n)
    (e : Empty → M) (v : Fin n → M) :
    (groundRankTableNameF P R t Q S q F X w Y N O b z).Realize e v ↔
      groundRankTableName (v P) (v R) (v t) (v Q) (v S) (v q) (v F) (v X)
        (v w) (v Y) (v N) (v O) (v b) (v z) := by
  simp only [groundRankTableNameF,groundRankTableName,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundNameFamilyTransfer,realize_groundFamilyEvaluation,
    realize_groundValueGraphName,Fin.snoc_last,Fin.snoc_castSucc]

def groundRankProjectedStage (P R t Q S q F X w Y a z : M) : Prop :=
  ∃ N O A D b β, groundRankPacket a N O A D b β ∧
    groundRankTableName P R t Q S q F X w Y N O b z

def groundRankProjectedStageF (P R t Q S q F X w Y a z : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let N := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
  let O := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc
  let A := (Fin.last (n+2)).castSucc.castSucc.castSucc
  let D := (Fin.last (n+3)).castSucc.castSucc
  let b := (Fin.last (n+4)).castSucc
  let β := Fin.last (n+5)
  exQ (exQ (exQ (exQ (exQ (exQ (groundRankPacketF (l a) N O A D b β ⊓
    groundRankTableNameF (l P) (l R) (l t) (l Q) (l S) (l q) (l F) (l X) (l w) (l Y)
      N O b (l z)))))))

theorem realize_groundRankProjectedStage (P R t Q S q F X w Y a z : Fin n)
    (e : Empty → M) (v : Fin n → M) :
    (groundRankProjectedStageF P R t Q S q F X w Y a z).Realize e v ↔
      groundRankProjectedStage (v P) (v R) (v t) (v Q) (v S) (v q) (v F)
        (v X) (v w) (v Y) (v a) (v z) := by
  simp only [groundRankProjectedStageF,groundRankProjectedStage,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_groundRankPacket,
    realize_groundRankTableName,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {P R t Q S q F X w Y N O b z A D β γ T C κ k r a : M}

theorem groundRankTableName.name (h : groundRankTableName P R t Q S q F X w Y N O b z) :
    groundName Q z := by
  obtain ⟨_,_,_,_,_,_,_,_,hz⟩ := h
  exact hz.1

theorem groundRankProjectedStage.name (h : groundRankProjectedStage P R t Q S q F X w Y a z) :
    groundName Q z := by
  obtain ⟨_,_,_,_,_,_,_,hz⟩ := h
  exact hz.name

theorem ground_rank_table_name [Countable M] (ho : forcingOrder P R t)
    (hf : groundPrefixStage P R T C w β Q S q F)
    (hA : groundLocalizedNameFamily P R t X β Y N A)
    (hD : groundLocalizedNameFamily P R t b β Y O D) :
    ∃ z, groundRankTableName P R t Q S q F X w Y N O b z := by
  obtain ⟨A',hA'⟩ := hA.project ho.preorder hf
  obtain ⟨D',hD'⟩ := hD.project ho.preorder hf
  obtain ⟨a,ha⟩ := hf.order.family_evaluation hA'.1 (fun _ _ he => hA'.name he)
  obtain ⟨d,hd⟩ := hf.order.family_evaluation hD'.1 (fun _ _ he => hD'.name he)
  obtain ⟨z,hz⟩ := hf.order.value_graph_name ha hd w
  exact ⟨z,A',D',a,d,hA',hD',ha,hd,hz⟩

theorem groundRankNameStage.project [Countable M]
    (h : groundRankNameStage P R t X κ k r Y a)
    (ho : forcingOrder P R t) (hf : groundPrefixStage P R T C w γ Q S q F)
    (hcut : groundRankPacketCut a β) (hβγ : isSubset β γ) :
    ∃ z, groundRankProjectedStage P R t Q S q F X w Y a z := by
  obtain ⟨N,O,A,D,b,β',_,_,_,_,_,_,hA,hD,hpack⟩ := h
  have eβ : β' = β := (show groundRankPacketCut a β' from ⟨N,O,A,D,b,hpack⟩).unique hcut
  subst β'
  obtain ⟨z,hz⟩ := ground_rank_table_name ho hf (hA.mono hβγ) (hD.mono hβγ)
  exact ⟨z,N,O,A,D,b,β,hpack,hz⟩

end Michael.Internal
