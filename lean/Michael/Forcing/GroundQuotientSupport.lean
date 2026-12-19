module

public import Michael.Forcing.GroundCapturedFunctions

/-!
# Old envelopes for internally countable sets of stage coordinates

This is the covering implication used when translating countable
supports after forcing with a proper prefix. It is not a name
translation theorem.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R t w B : M} {G : Set M}

theorem GroundGeneric.countable_ground_envelope (hg : GroundGeneric P R G)
    (ho : forcingOrder P R t) (hw : omegaSet w) (hm : groundMasterSupply P R w)
    {A : hg.Extension ho.preorder} (hA : isSubset A (hg.embed ho B))
    (hAw : embeds A (hg.embed ho w)) :
    ∃ D, isSubset D B ∧ embeds D w ∧ isSubset A (hg.embed ho D) := by
  let _ := hg.zfc ho
  by_cases hne : ∃ a, belongs a A
  · obtain ⟨f,hf⟩ := hAw.enumeration hne
    obtain ⟨C,hC,hcap⟩ := hg.function_capture_values ho hw hm (embeds.refl w) (hf.1.widen hA)
    obtain ⟨D,hD,_⟩ := ground_intersection_set C B
    refine ⟨D,fun y hy => ((hD y).mp hy).2,
      hC.of_subset (fun y hy => ((hD y).mp hy).1),?_⟩
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hf.2 y hy
    obtain ⟨x,hx0,rfl⟩ := (hg.belongs_embed_iff ho x w).mp hx
    obtain ⟨y,hy0,rfl⟩ := (hg.belongs_embed_iff ho y B).mp (hA y hy)
    exact (hg.embed_mem ho y D).mpr ((hD y).mpr ⟨hcap x hx0 y hy0 hxy,hy0⟩)
  · obtain ⟨e,_,he⟩ := hw.1.1
    exact ⟨e,fun _ h => (he _ h).elim,
      embeds.subset (fun a ha => (he a ha).elim),fun y hy => (hne ⟨y,hy⟩).elim⟩

end Michael.Internal
