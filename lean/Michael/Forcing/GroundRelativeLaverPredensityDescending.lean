module

public import Michael.Forcing.GroundRelativeLaverPredensityRowHull
public import Michael.Forcing.GroundTableChoice

/-!
# Internal descending sequences deciding all rows

The ambient model of set theory need not be well founded. Both the
recursion and its induction run over that model's own natural numbers.
The fallback makes recursion total on arbitrary input graphs; induction
eliminates it on the actual sequence. No finiteness hypothesis is needed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {x i g y F : M}

def groundDecisionStep (L b B W x i g y : M) : Prop :=
  graphAt L y x ∧ (∃ v, groundDecision L b B W i y v) ∧
    ∀ j z, belongs j i → graphAt g j z → graphAt L y z

def groundDecisionStepF {k : ℕ} (L b B W x i g y : Fin k) : Code k :=
  groundReindex (graphAtF 0 7 4 ⊓
    (exQ (groundDecisionF 0 1 2 3 5 7 8) ⊓
      allQ (allQ (impQ (belongsF 8 5) (impQ (graphAtF 6 8 9) (graphAtF 0 7 9))))))
    ![L,b,B,W,x,i,g,y]

theorem realize_groundDecisionStep {k : ℕ} (L b B W x i g y : Fin k) (a : Empty → M) (u : Fin k → M) :
    (groundDecisionStepF L b B W x i g y).Realize a u ↔
      groundDecisionStep (u L) (u b) (u B) (u W) (u x) (u i) (u g) (u y) := by
  simp only [groundDecisionStepF,groundDecisionStep,realize_groundReindex,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundDecision]
  rfl

theorem groundDecisionTable.descending (ht : groundDecisionTable L b w B W)
    (hw : omegaSet w) (hl : preorderOn S L) (hx : graphAt L x b) :
    ∃ F, functionOn F w ∧ ∀ i y, graphAt F i y → groundDecisionStep L b B W x i F y := by
  let φ : Code 8 := groundDecisionStepF 0 1 2 3 4 5 6 7 ⊔
    (sameF 7 4 ⊓ notQ (exQ (groundDecisionStepF 0 1 2 3 4 5 6 8)))
  let u : Fin 5 → M := ![L,b,B,W,x]
  have eq (i g y) : groundStep φ u i g y ↔ groundDecisionStep L b B W x i g y ∨
      (y = x ∧ ¬∃ z, groundDecisionStep L b B W x i g z) := by
    simp only [groundStep,φ,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
      notQ,exQ,BoundedFormula.realize_not,BoundedFormula.realize_ex,realize_same,
      realize_groundDecisionStep]
    rfl
  obtain ⟨c,hc,hstep⟩ := ground_step_selector S φ u
  obtain ⟨F,⟨hF,he⟩,_⟩ := ground_ordinal_recursion w hw.ordinal (groundSelectedStepF φ)
    (Fin.snoc (Fin.snoc u S) c) (by
      intro i _ g _
      apply hc
      by_cases ha : ∃ z, groundDecisionStep L b B W x i g z
      · obtain ⟨z,hz⟩ := ha
        exact ⟨z,(hl.2.1 _ _ hz.1).1,(eq i g z).mpr (.inl hz)⟩
      · exact ⟨x,(hl.2.1 _ _ hx).1,(eq i g x).mpr (.inr ⟨rfl,ha⟩)⟩)
  let ψ : Code 8 := impQ (belongsF 7 6) (allQ (impQ (graphAtF 5 7 8)
    (groundDecisionStepF 0 1 2 3 4 7 5 8)))
  let v : Fin 7 → M := ![L,b,B,W,x,F,w]
  have eq' (i) : ψ.Realize default (Fin.snoc v i) ↔ belongs i w →
      ∀ y, graphAt F i y → groundDecisionStep L b B W x i F y := by
    simp only [ψ,allQ,impQ,BoundedFormula.realize_imp,BoundedFormula.realize_all,
      realize_graphAt,realize_belongs,realize_groundDecisionStep]
    rfl
  refine ⟨F,hF,?_⟩
  have ind := ground_ordinal_induction ψ v
  simp only [eq'] at ind
  intro i y hy
  have hi := hF.domain hy
  apply ind _ i (hw.member_ordinal hi) hi y hy
  intro k _ ih hk t hkt
  obtain ⟨g,hg,hgf,hgt⟩ := he _ _ hkt
  have hext : ∃ r, groundDecisionStep L b B W x k g r := by
    rcases hw.zero_or_successor hk with h0|⟨j,hj,hjk⟩
    · obtain ⟨r,z,hrx,hrz⟩ := (ht _ hk).2 _ hx
      exact ⟨r,hrx,⟨z,hrz⟩,fun d _ hd => (h0 d hd).elim⟩
    · have hjk' := (hjk j).mpr (.inr rfl)
      obtain ⟨a,hja,_⟩ := hg.entry hjk'
      have hprev := ih j hjk' hj a (hja.mono hgf)
      obtain ⟨r,z,hra,hrz⟩ := (ht _ hk).2 a (hl.2.2 _ _ _ hprev.1 hx)
      refine ⟨r,hl.2.2 _ _ _ hra hprev.1,⟨z,hrz⟩,?_⟩
      intro d e hdk hde
      rcases (hjk d).mp hdk with hd|rfl
      · exact hl.2.2 _ _ _ hra (hprev.2.2 d e hd (hde.mono hgf))
      · exact hg.single hja hde ▸ hra
  have ht' := ((eq k g t).mp (hstep _ _ _ hgt)).resolve_right (fun h => h.2 hext)
  refine ⟨ht'.1,ht'.2.1,?_⟩
  intro j z hj hz
  obtain ⟨z',hz',_⟩ := hg.entry hj
  obtain rfl := hF.single hz (hz'.mono hgf)
  exact ht'.2.2 j _ hj hz'

end Michael.Internal
