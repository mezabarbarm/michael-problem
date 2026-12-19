module

public import Michael.Forcing.GroundRelativeLaverPredensityTransition
public import Michael.Forcing.GroundCSLaverClosure
public import Michael.Forcing.GroundTopologyFinite

/-!
# Internal simultaneous choice of candidates, one for every cutoff

Keep the two old labels in one pair-valued function and the new slaloms
in a separate sequence. The former is total even at an inactive label:
this lets the old master process one name for an ordinary total function.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


def groundWordCandidateAt (w L b B W σ Z τ J D U d x v m a k z C : M) : Prop :=
  belongs a U → ∃ l s t, graphAt m k l ∧ pairCode z s t ∧
    groundWordCandidate w L b B W σ Z τ J D U d x v l s t C

def groundWordCandidateAtF {n : ℕ} (w L b B W σ Z τ J D U d x v m a k z C : Fin n) : Code n :=
  groundReindex (impQ (belongsF 15 10) (exQ (exQ (exQ (graphAtF 14 16 19 ⊓
    (pairCodeF 17 20 21 ⊓ groundWordCandidateF 0 1 2 3 4 5 6 7 8 9 10 11 12 13 19 20 21 18))))))
    ![w,L,b,B,W,σ,Z,τ,J,D,U,d,x,v,m,a,k,z,C]

theorem realize_groundWordCandidateAt {n : ℕ} (w L b B W σ Z τ J D U d x v m a k z C : Fin n)
    (u : Empty → M) (r : Fin n → M) :
    (groundWordCandidateAtF w L b B W σ Z τ J D U d x v m a k z C).Realize u r ↔
      groundWordCandidateAt (r w) (r L) (r b) (r B) (r W) (r σ) (r Z) (r τ) (r J)
        (r D) (r U) (r d) (r x) (r v) (r m) (r a) (r k) (r z) (r C) := by
  simp only [groundWordCandidateAtF,groundWordCandidateAt,realize_groundReindex,impQ,exQ,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,realize_pairCode,realize_groundWordCandidate]
  rfl

def groundWordSequence (w L b B W σ Z τ J D U d x v m a X N Y : M) : Prop :=
  functionGraph N w X ∧ functionOn Y w ∧ ∀ k z C, graphAt N k z → graphAt Y k C →
    groundWordCandidateAt w L b B W σ Z τ J D U d x v m a k z C

def groundWordSequenceF : Code 19 :=
  functionGraphF 17 0 16 ⊓ (functionOnF 18 0 ⊓ allQ (allQ (allQ
    (impQ (graphAtF 17 19 20) (impQ (graphAtF 18 19 21)
      (groundWordCandidateAtF 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 19 20 21))))))

theorem realize_groundWordSequence (u : Empty → M) (r : Fin 19 → M) :
    groundWordSequenceF.Realize u r ↔
      groundWordSequence (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8)
        (r 9) (r 10) (r 11) (r 12) (r 13) (r 14) (r 15) (r 16) (r 17) (r 18) := by
  simp only [groundWordSequenceF,groundWordSequence,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_functionOn,realize_functionGraph,realize_graphAt,realize_groundWordCandidateAt]
  rfl

variable {σ τ J D d x v a k z C X N Y : M}

theorem ground_word_sequence (hx : ∃ z, belongs z X)
    (h : belongs a U → ∀ k, belongs k w → ∃ l s t C, graphAt m k l ∧
      (∃ z, belongs z X ∧ pairCode z s t) ∧
      groundWordCandidate w L b B W σ Z τ J D U d x v l s t C) :
    ∃ N Y, groundWordSequence w L b B W σ Z τ J D U d x v m a X N Y := by
  let r : Fin 17 → M := ![w,L,b,B,W,σ,Z,τ,J,D,U,d,x,v,m,a,X]
  let φ : Code 19 := belongsF 18 16 ⊓ exQ
    (groundWordCandidateAtF 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 17 18 19)
  have ef (k z : M) : φ.Realize default (Fin.snoc (Fin.snoc r k) z) ↔
      belongs z X ∧ ∃ C, groundWordCandidateAt w L b B W σ Z τ J D U d x v m a k z C := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_groundWordCandidateAt]
    rfl
  obtain ⟨N,hN,hN'⟩ := ground_uniformize w φ r (by
    intro k hk
    by_cases ha : belongs a U
    · obtain ⟨l,s,t,C,hm,⟨z,hz,hpair⟩,hc⟩ := h ha k hk
      exact ⟨z,(ef k z).mpr ⟨hz,C,fun _ => ⟨l,s,t,hm,hpair,hc⟩⟩⟩
    · obtain ⟨z,hz⟩ := hx
      exact ⟨z,(ef k z).mpr ⟨hz,w,fun hu => (ha hu).elim⟩⟩)
  let ψ : Code 19 := exQ (graphAtF 16 17 19 ⊓
    groundWordCandidateAtF 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 17 19 18)
  let r' : Fin 17 → M := ![w,L,b,B,W,σ,Z,τ,J,D,U,d,x,v,m,a,N]
  have eg (k C : M) : ψ.Realize default (Fin.snoc (Fin.snoc r' k) C) ↔
      ∃ z, graphAt N k z ∧ groundWordCandidateAt w L b B W σ Z τ J D U d x v m a k z C := by
    simp only [ψ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundWordCandidateAt]
    rfl
  obtain ⟨Y,hY,hY'⟩ := ground_uniformize w ψ r' (by
    intro k hk
    obtain ⟨z,hz,_⟩ := hN.entry hk
    obtain ⟨C,hC⟩ := ((ef k z).mp (hN' k z hz)).2
    exact ⟨C,(eg k C).mpr ⟨z,hz,hC⟩⟩)
  refine ⟨N,Y,?_,hY,?_⟩
  · obtain ⟨_,hg⟩ := hN
    exact hg.restrict_range (fun k z hz => ((ef k z).mp (hN' k z hz)).1)
  · intro k z C hz hC
    obtain ⟨z',hz',ht⟩ := (eg _ _).mp (hY' k C hC)
    obtain rfl := hN.single hz hz'
    exact ht

theorem groundWordSequence.lists
    (h : groundWordSequence w L b B W σ Z τ J D U d x v m a X N Y)
    (ha : belongs a U) : groundCSLists w d Y := by
  refine ⟨h.2.1,?_⟩
  intro k C hC
  obtain ⟨z,_,hz,_⟩ := h.1.2 _ (h.2.1.domain hC)
  obtain ⟨_,_,_,_,_,hc⟩ := h.2.2 _ _ _ hz hC ha
  exact hc.2.2.2.2.2.1

end Michael.Internal
