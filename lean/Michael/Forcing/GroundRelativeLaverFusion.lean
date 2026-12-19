module

public import Michael.Forcing.GroundRelativeLaverDiagonal

/-!
# The list-selection part of countable-cofinality Laver fusion

The candidate with index k must first agree with the previous
interpretation on m(k) coordinates. For general widths, agreement just
on k coordinates need not suffice. Choose m internally *before* taking
the candidate lists. The eventual-inclusion hypothesis below applies
to a single diagonal slalom, not to each candidate with a separate
threshold. This is the quantifier order needed in the fusion argument.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w f g F H m C N n : M}

/-- For the k-th candidate decide at least m(k) letters. -/
def groundLaverCutoffs (w g m : M) : Prop :=
  functionGraph m w w ∧ ∀ k l, graphAt m k l → belongs k l ∧
    ∀ i b, graphAt g i b → ¬ belongs i l → belongs k b

theorem groundWidth.cutoffs (hw : omegaSet w) (hg : groundWidth w g) :
    ∃ m, groundLaverCutoffs w g m := by
  let φ : Code 4 := belongsF 3 0 ⊓ (belongsF 2 3 ⊓
    allQ (allQ (impQ (graphAtF 1 4 5) (impQ (notQ (belongsF 4 3)) (belongsF 2 5)))))
  have hφ (k l : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,g] k) l) ↔
      belongs l w ∧ belongs k l ∧
        ∀ i b, graphAt g i b → ¬ belongs i l → belongs k b := by
    simp only [φ,allQ,impQ,notQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,BoundedFormula.realize_inf,realize_graphAt,realize_belongs]
    rfl
  obtain ⟨m,hm,he⟩ := ground_uniformize w φ ![w,g] (by
    intro k hk
    simp only [hφ]
    obtain ⟨j,hj,hkj⟩ := hw.1.2 k hk
    obtain ⟨a,ha,ht⟩ := hg.2.2 j hj
    obtain ⟨l,hl,hal,hkl⟩ := hw.bound_step ha hk
    exact ⟨l,hl,hkl,fun i b hb hi =>
      ht i b hb (fun e => hi (hal i e)) k ((hkj k).mpr (.inr rfl))⟩)
  simp only [hφ] at he
  exact ⟨m,hm.bounded_by (fun k l h => (he k l h).1),fun k l h => (he k l h).2⟩

/-- A tail inclusion for the diagonal gives a choice k>n with the
desired tail inclusion for the k-th candidate, from m(k) onward. -/
theorem groundLaverCutoffs.select (hw : omegaSet w) (hf : groundWidth w f)
    (hg : groundWidth w g)
    (hsq : ∀ i a b, graphAt f i a → graphAt g i b →
      ∀ W, groundProduct W b b → embeds W a)
    (hm : groundLaverCutoffs w g m)
    (hF : functionOn F w) (hs : ∀ k S, graphAt F k S → groundSlalom w g S) :
    ∃ C, groundSlalom w f C ∧
      (∀ i Y, graphAt C i Y → ∀ y, belongs y Y →
        ∃ k S X, graphAt F k S ∧ graphAt S i X ∧ belongs y X) ∧
      ∀ H N, belongs N w → groundSlalomTail w N C H →
        ∀ n, belongs n w → ∃ k l S, belongs k w ∧ belongs n k ∧
          graphAt m k l ∧ graphAt F k S ∧ groundSlalomTail w l S H := by
  obtain ⟨C,hC,he⟩ := groundSlalom.diagonal hw hf hg hsq hF hs
  refine ⟨C,hC,?_,?_⟩
  · intro i Y hY y hy
    obtain ⟨b,_,hb,_⟩ := hg.1.2 i (hC.1.domain hY)
    obtain ⟨k,_,S,X,hS,hX,hyX⟩ := (he _ _ _ hY hb y).mp hy
    exact ⟨k,S,X,hS,hX,hyX⟩
  · intro H N hN ht n hn
    obtain ⟨k,hk,hNk,hnk⟩ := hw.bound_step hN hn
    obtain ⟨l,hl,hkl,_⟩ := hm.1.2 k hk
    obtain ⟨S,hS,_⟩ := hF.entry hk
    refine ⟨k,l,S,hk,hnk,hkl,hS,?_⟩
    intro i hi hni X Y hX hY y hy
    have hiN : ¬ belongs i N :=
      fun e => hni ((hw.member_ordinal hl).1 _ (hm.2 _ _ hkl).1 i (hNk _ e))
    obtain ⟨b,_,hb,_⟩ := hg.1.2 i hi
    obtain ⟨Z,hZ,_⟩ := hC.1.entry hi
    apply ht i hi hiN Z Y hZ hY y
    exact (he _ _ _ hZ hb y).mpr ⟨k,(hm.2 _ _ hkl).2 i b hb hni,S,X,hS,hX,hy⟩

omit [M ⊨ ZFC.theory] in
/-- The selected packet works simultaneously for every interpretation
agreeing with the old word up to l and obeying the new lists thereafter.
This formulation also allows a different candidate in each generic. -/
theorem groundSlalomTail.splice {S l v : M} (ht : groundSlalomTail w l S H)
    (hs : functionOn S w)
    (hv : ∀ i x Y, graphAt v i x → graphAt H i Y → belongs x Y)
    (i x Y : M) (hi : belongs i w) (hY : graphAt H i Y)
    (hinit : belongs i l → graphAt v i x)
    (hrest : ¬ belongs i l → ∀ X, graphAt S i X → belongs x X) :
    belongs x Y := by
  by_cases h : belongs i l
  · exact hv i x Y (hinit h) hY
  obtain ⟨X,hX,_⟩ := hs.entry hi
  exact ht i hi h X Y hX hY x (hrest h X hX)

/-- No growth-rate assumption beyond the original Laver width. The
cutoffs are chosen uniformly before the sequence of candidate slaloms. -/
theorem groundWidth.fusion_choice (hw : omegaSet w) (hf : groundWidth w f) :
    ∃ g m, groundWidth w g ∧ groundLaverCutoffs w g m ∧
      ∀ F, functionOn F w → (∀ k S, graphAt F k S → groundSlalom w g S) →
      ∃ C, groundSlalom w f C ∧
        (∀ i Y, graphAt C i Y → ∀ y, belongs y Y →
          ∃ k S X, graphAt F k S ∧ graphAt S i X ∧ belongs y X) ∧
        ∀ H N, belongs N w → groundSlalomTail w N C H →
          ∀ n, belongs n w → ∃ k l S, belongs k w ∧ belongs n k ∧
            graphAt m k l ∧ graphAt F k S ∧ belongs n l ∧
            ∀ v, (∀ i x Y, graphAt v i x → graphAt H i Y → belongs x Y) →
              ∀ i x Y, belongs i w → graphAt H i Y →
                (belongs i l → graphAt v i x) →
                (¬ belongs i l → ∀ X, graphAt S i X → belongs x X) → belongs x Y := by
  obtain ⟨g,hg,hsq⟩ := groundWidth.sqrt hw hf
  obtain ⟨m,hm⟩ := groundWidth.cutoffs hw hg
  refine ⟨g,m,hg,hm,?_⟩
  intro F hF hs
  obtain ⟨C,hC,he,hpick⟩ := groundLaverCutoffs.select hw hf hg hsq hm hF hs
  refine ⟨C,hC,he,?_⟩
  intro H N hN ht n hn
  obtain ⟨k,l,S,hk,hnk,hkl,hS,h⟩ := hpick H N hN ht n hn
  have hl := hm.1.value hk hkl
  exact ⟨k,l,S,hk,hnk,hkl,hS,(hw.member_ordinal hl).1 k (hm.2 _ _ hkl).1 n hnk,
    fun _ hv => h.splice (hs k S hS).1 hv⟩

end Michael.Internal
