module

public import Michael.Ultra.GroundUltraGenericSelected
public import Michael.Forcing.GroundFiniteSubsetsPreservation

/-! # A single ground range for all subrows in the generic extension

Only the range, not the selecting function, is old.  A word in a row
has internally finite length and a subrow is internally finite; both
finite-coding arguments also apply to a nonstandard ground model.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t : M} {G : Set M}

theorem GroundGeneric.ultraSelected_range (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    {z E H D : hg.Extension ho.preorder} (hz : hg.ultraBranch ho w Ω L U z)
    (hc : groundUltraChain (hg.embed ho w) z E H) (hD : functionOn D (hg.embed ho w))
    (hsub : ∀ i V A, graphAt D i V → graphAt E i A → isSubset V A) :
    ∃ B, functionGraph D (hg.embed ho w) (hg.embed ho B) ∧ ∀ Y, belongs Y B → groundFinite Y w := by
  let _ := hg.zfc ho
  obtain ⟨C,hC,_⟩ := ground_sequences w hw
  obtain ⟨B,hB,_⟩ := ground_finite_subsets C w
  refine ⟨B,hD.bounded_by ?_,fun Y hY => ((hB Y).mp hY).2⟩
  intro i V hiV
  have hi := hD.domain hiV
  obtain ⟨A,hiA,_⟩ := hc.rows.entry hi
  obtain ⟨e,hie,_⟩ := hc.entries.entry hi
  obtain ⟨m,_,him,_⟩ := hc.lengths.2 i hi
  have hr := (hc.pairing i e A m hie hiA him).2
  have hs := hsub i V A hiV hiA
  apply (hg.embed_finiteSubsets ho hw hB V).mpr
  refine ⟨?_,hr.2.2.1.of_subset hs⟩
  intro v hv
  exact (hg.embed_sequences ho hw hC v).mpr ⟨m,hr.1,(hr.2.2.2.2 v (hs v hv)).1⟩

end Michael.Internal

