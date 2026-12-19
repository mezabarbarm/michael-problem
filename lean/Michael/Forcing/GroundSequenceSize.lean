module

public import Michael.Forcing.GroundFunctions

/-! # Internal enumerations of finite sequence spaces -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w A i X T : M}

theorem groundFunctions.finite_countable (hw : omegaSet w) (ha : embeds A w)
    (hi : belongs i w) (hX : groundFunctions X i A) : embeds X w := by
  let φ : Code 3 := allQ (impQ (groundFunctionsF 3 2 0) (embedsF 3 1))
  have h := ground_omega_induction hw φ ![A,w]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_groundFunctions,realize_embeds] at h
  apply h _ _ i hi X hX
  · intro i he X hX
    obtain ⟨e,hew,he'⟩ := hw.1.1
    have empty (f : M) (hf : belongs f X) : isEmptySet f := by
      intro p hp
      obtain ⟨x,hx,_,_,_⟩ := ((hX f).mp hf).1 p hp
      exact he x hx
    exact ground_injection X w (isEmptySetF 1) (default : Fin 0 → M)
      (fun _ y => isEmptySet y) (fun _ _ => realize_isEmptySet _ _ _)
      (fun _ _ => ⟨e,he',fun _ hy => hy.unique he'⟩)
      (fun _ _ _ hy => (he'.unique hy) ▸ hew)
      (fun f hf g hg _ _ _ => (empty f hf).unique (empty g hg))
  · intro i hi ih j hs X hX
    obtain ⟨S,hS,_⟩ := ground_functions i A
    obtain ⟨W,hW,_⟩ := ground_product S A
    obtain ⟨V,hV,_⟩ := ground_product w w
    exact (groundFunctions.successor_embeds hs hX hS hW).trans
      ((hW.embeds hV (ih S hS) ha).trans
        (embeds_pairs_omega hw (fun p hp => (hV p).mp hp)))

theorem groundSequences.countable (hw : omegaSet w) (ha : embeds A w)
    (hT : groundSequences T A w) : embeds T w := by
  obtain ⟨B,F,hF,h⟩ := ground_function w (groundFunctionsF 2 1 0) ![A] (by
    intro i _
    simp only [realize_groundFunctions]
    exact ground_functions i A)
  have hF' : functionOn F w := ⟨B,hF.1⟩
  have row (i : M) (hi : belongs i w) (X : M) (hx : graphAt F i X) :
      groundFunctions X i A :=
    (realize_groundFunctions _ _ _ _ _).mp ((h i hi X).mp hx)
  refine embeds_indexed_union_omega hw (embeds.refl w) hF'
    (fun i hi X hx => groundFunctions.finite_countable hw ha hi (row i hi X hx)) ?_
  intro f hf
  obtain ⟨i,hi,hfi⟩ := (hT f).mp hf
  obtain ⟨X,_,hX,_⟩ := hF.1.2 i hi
  exact ⟨i,hi,X,hX,(row i hi X hX f).mpr hfi⟩

end Michael.Internal
