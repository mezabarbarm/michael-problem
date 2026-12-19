module

public import Michael.Ultra.GroundDirected
public import Michael.Forcing.GroundTableChoice

/-!
# Bar induction for the internal Baire tree

If a set of finite words meets every internal branch and contains each
word all of whose children it contains, then it contains the empty word.
A counterexample would give a branch by ordinal recursion within M.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w E o x m : M}

theorem functionGraph.prefix (hx : functionGraph x w w) (hm : isSubset m w) :
    ∃ t, functionGraph t m w ∧ groundRestriction t x m := by
  obtain ⟨t,ht,_⟩ := (show functionOn x w from ⟨w,hx⟩).restrict hm
  exact ⟨t,ht.1.bounded_by (fun i a hia => hx.value (hm i (ht.1.domain hia)) (hia.mono ht.2)),ht⟩

theorem ground_bar_induction (hw : omegaSet w) (ho : isEmptySet o)
    (hbar : ∀ x, functionGraph x w w → ∃ i, belongs i w ∧
      ∃ s, groundRestriction s x i ∧ belongs s E)
    (hstep : ∀ i, belongs i w → ∀ s, functionGraph s i w →
      (∀ n, belongs n w → ∃ t, groundUltraNext w s n t ∧ belongs t E) → belongs s E) :
    belongs o E := by
  by_contra hn
  let φ : Code 5 := belongsF 4 0 ⊓
    impQ (functionGraphF 3 2 0 ⊓ notQ (belongsF 3 1))
      (allQ (impQ (groundUltraNextF 0 3 4 5) (notQ (belongsF 5 1))))
  have hv (i s n : M) : groundStep φ ![w,E] i s n ↔ belongs n w ∧
      (functionGraph s i w ∧ ¬belongs s E → ∀ t, groundUltraNext w s n t → ¬belongs t E) := by
    simp only [groundStep,φ,allQ,impQ,notQ,BoundedFormula.realize_inf,
      BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
      realize_belongs,realize_functionGraph,realize_groundUltraNext]
    rfl
  obtain ⟨c,hc,hc'⟩ := ground_step_selector w φ ![w,E]
  obtain ⟨x,⟨hx,he⟩,_⟩ := ground_ordinal_recursion w hw.ordinal (groundSelectedStepF φ)
    (Fin.snoc (Fin.snoc ![w,E] w) c) (by
      intro i hi s _
      apply hc
      by_cases h : functionGraph s i w ∧ ¬belongs s E
      · have hex : ∃ n, belongs n w ∧ ∀ t, groundUltraNext w s n t → ¬belongs t E := by
          by_contra! he
          exact h.2 (hstep i hi s h.1 he)
        obtain ⟨n,hN,ht⟩ := hex
        exact ⟨n,hN,(hv i s n).mpr ⟨hN,fun _ => ht⟩⟩
      obtain ⟨n,hN,_⟩ := hw.1.1
      exact ⟨n,hN,(hv i s n).mpr ⟨hN,fun h' => (h h').elim⟩⟩)
  have step (i n : M) (h : graphAt x i n) :
      ∃ s, groundRestriction s x i ∧ groundStep φ ![w,E] i s n := by
    obtain ⟨s,hs,hsub,hφ⟩ := he i n h
    exact ⟨s,⟨hs,hsub⟩,hc' i s n hφ⟩
  have hfx : functionGraph x w w := hx.bounded_by (by
    intro i n hi
    obtain ⟨s,_,h⟩ := step i n hi
    exact ((hv i s n).mp h).1)
  have h := ground_omega_induction hw (exQ (groundRestrictionF 3 0 2 ⊓
    notQ (belongsF 3 1))) ![x,E]
  simp only [exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_groundRestriction,realize_belongs] at h
  have bad (i : M) (hi : belongs i w) : ∃ s, groundRestriction s x i ∧ ¬belongs s E := by
    apply h _ _ i hi
    · intro i hi
      exact ⟨o,⟨⟨w,fun a ha => (ho a ha).elim,fun a ha => (hi a ha).elim⟩,
        fun a ha => (ho a ha).elim⟩,hn⟩
    · rintro i hi ⟨s,hs,hbad⟩ j hij
      obtain ⟨n,hxn,_⟩ := hx.entry hi
      obtain ⟨s',hs',hstep'⟩ := step i n hxn
      obtain rfl := hs.unique hx hs'
      obtain ⟨s',hfs,hs'⟩ := hfx.prefix (hw.transitive i hi)
      obtain rfl := hs.unique hx hs'
      have hj : isSubset j w := by
        intro k hk
        rcases (hij k).mp hk with h|rfl
        · exact hw.transitive i hi k h
        · exact hi
      obtain ⟨t,hft,ht⟩ := hfx.prefix hj
      have hst := hs.nested ht hx (fun a ha => (hij a).mpr (.inl ha))
      have hnext : groundUltraNext w s n t :=
        ⟨i,j,hfs,hij,hft,hst.2,(ht.at_iff hx ((hij i).mpr (.inr rfl)) n).mpr hxn⟩
      exact ⟨t,ht,((hv i s n).mp hstep').2 ⟨hfs,hbad⟩ t hnext⟩
  obtain ⟨i,hi,s,hs,hse⟩ := hbar x hfx
  obtain ⟨t,ht,hte⟩ := bad i hi
  exact hte (hs.unique hx ht ▸ hse)

end Michael.Internal
