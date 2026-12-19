module

public import Michael.Ultra.GroundInvariantLimits
public import Michael.Forcing.GroundTableChoice

/-!
# Internal recursion of invariant families with arbitrary definable tasks

The recursion applies to ω and ω₁, or to any ordinal whose proper
initial segments inject into ω. A first bad index is excluded by
Separation in the model. No induction over the external order is used.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω w H A κ : M}

def groundUltraGoal (φ : Code (n+2)) (v : Fin n → M) (i B : M) : Prop :=
  φ.Realize default (Fin.snoc (Fin.snoc v i) B)

def groundUltraStepF (φ : Code (n+2)) : Code (n+4+3) :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let Ω := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let w := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let H := (Fin.last (n+2)).castSucc.castSucc.castSucc.castSucc.castSucc
  let A := (Fin.last (n+3)).castSucc.castSucc.castSucc.castSucc
  let i := (Fin.last (n+4)).castSucc.castSucc.castSucc
  let F := (Fin.last (n+5)).castSucc.castSucc
  let B := (Fin.last (n+6)).castSucc
  let C := Fin.last (n+7)
  exQ (groundUltraPastF F A C ⊓
    impQ (groundUltraGoodF Ω w H A C ⊓ embedsF C w)
      (isSubsetF C B ⊓ (groundUltraGoodF Ω w H A B ⊓ (embedsF B w ⊓
        groundReindex φ (Fin.snoc (Fin.snoc l i) B)))))

theorem realize_groundUltraStep (φ : Code (n+2)) (v : Fin n → M) (Ω w H A i F B : M) :
    groundStep (groundUltraStepF φ) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v Ω) w) H) A) i F B ↔
      ∃ C, groundUltraPast F A C ∧ (groundUltraGood Ω w H A C ∧ embeds C w →
        isSubset C B ∧ groundUltraGood Ω w H A B ∧ embeds B w ∧ groundUltraGoal φ v i B) := by
  simp only [groundStep,groundUltraStepF,groundUltraGoal,exQ,impQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundUltraPast,
    realize_groundUltraGood,realize_embeds,realize_isSubset,realize_groundReindex,
    Fin.comp_snoc,Fin.snoc_last,Fin.snoc_castSucc]
  simp only [Function.comp_def,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem ground_ultra_recursion (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (ha : groundUltraGood Ω w H A A) (ha' : embeds A w)
    (hκ : ordinalSet κ) (hsmall : ∀ i, belongs i κ → embeds i w)
    (φ : Code (n+2)) (v : Fin n → M)
    (hstep : ∀ i, belongs i κ → ∀ C, groundUltraGood Ω w H A C → embeds C w →
      ∃ B, isSubset C B ∧ groundUltraGood Ω w H A B ∧ embeds B w ∧ groundUltraGoal φ v i B) :
    ∃ D, groundUltraGood Ω w H A D ∧ (embeds κ w → embeds D w) ∧
      ∀ i, belongs i κ → ∃ B, isSubset B D ∧ groundUltraGoal φ v i B := by
  let u : Fin (n+4) → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v Ω) w) H) A
  obtain ⟨W,hW⟩ := ground_powerset H
  obtain ⟨c,hc,hc'⟩ := ground_step_selector W (groundUltraStepF φ) u
  obtain ⟨T,⟨ht,he⟩,_⟩ := ground_ordinal_recursion κ hκ (groundSelectedStepF (groundUltraStepF φ))
    (Fin.snoc (Fin.snoc u W) c) (by
      intro i hi F hf
      apply hc
      obtain ⟨C,hC,_⟩ := ground_ultra_past hf A
      by_cases h : groundUltraGood Ω w H A C ∧ embeds C w
      · obtain ⟨B,hB⟩ := hstep i hi C h.1 h.2
        exact ⟨B,(hW B).mpr hB.2.1.2.1,(realize_groundUltraStep φ v Ω w H A i F B).mpr
          ⟨C,hC,fun _ => hB⟩⟩
      · exact ⟨A,(hW A).mpr ha.2.1,(realize_groundUltraStep φ v Ω w H A i F A).mpr
          ⟨C,hC,fun h' => (h h').elim⟩⟩)
  have step (i B : M) (hB : graphAt T i B)
      (ih : ∀ j, belongs j i → ∀ D, graphAt T j D → groundUltraValid Ω w H A T j D) :
      groundUltraValid Ω w H A T i B ∧ groundUltraGoal φ v i B := by
    obtain ⟨F,hf,hft,h⟩ := he i B hB
    have hr : groundRestriction F T i := ⟨hf,hft⟩
    obtain ⟨C,hC,h⟩ := (realize_groundUltraStep φ v Ω w H A i F B).mp (hc' i F B h)
    have hv (j D : M) (hj : graphAt F j D) : groundUltraValid Ω w H A F j D := by
      have hh := ih j (hf.domain hj) D (hj.mono hft)
      exact ⟨hh.1,hh.2.1,fun k hk E hE => hh.2.2 k hk E (hE.mono hft)⟩
    obtain ⟨hcb,hgood,hcount,hgoal⟩ := h
      ⟨hC.good hw hΩ ha hf (hκ.member (ht.domain hB)) hv,
        hC.small hw ha' hf (hsmall i (ht.domain hB)) (fun j D hj => (hv j D hj).2.1)⟩
    exact ⟨⟨hgood,hcount,fun j hj D hD x hx =>
      hcb x ((hC x).mpr (.inr ⟨j,D,(hr.at_iff ht hj D).mpr hD,hx⟩))⟩,hgoal⟩
  obtain ⟨E,hE⟩ := ground_separate κ (exQ (graphAtF 4 5 6 ⊓
    notQ (groundUltraValidF 0 1 2 3 4 5 6))) ![Ω,w,H,A,T]
  have bad (i : M) : belongs i E ↔ belongs i κ ∧
      ∃ B, graphAt T i B ∧ ¬groundUltraValid Ω w H A T i B := by
    simp only [hE,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,realize_graphAt,realize_groundUltraValid]
    rfl
  have valid (i B : M) (hi : graphAt T i B) : groundUltraValid Ω w H A T i B := by
    by_contra hn
    obtain ⟨j,hj,hmin⟩ := ground_minimal ⟨i,(bad i).mpr ⟨ht.domain hi,B,hi,hn⟩⟩
    obtain ⟨_,D,hD,hn⟩ := (bad j).mp hj
    refine hn (step j D hD ?_).1
    intro k hk X hx
    by_contra he
    exact hmin k hk ((bad k).mpr ⟨ht.domain hx,X,hx,he⟩)
  obtain ⟨D,hD,_⟩ := ground_ultra_past ht A
  refine ⟨D,hD.good hw hΩ ha ht hκ valid,
    fun h => hD.small hw ha' ht h (fun i B hx => (valid i B hx).2.1),?_⟩
  intro i hi
  obtain ⟨B,hB,_⟩ := ht.entry hi
  exact ⟨B,fun x hx => (hD x).mpr (.inr ⟨i,B,hB,hx⟩),
    (step i B hB (fun j _ => valid j)).2⟩

end Michael.Internal
