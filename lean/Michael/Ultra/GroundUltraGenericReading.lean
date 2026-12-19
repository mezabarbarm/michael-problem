module

public import Michael.Ultra.GroundSlowTail
public import Michael.Ultra.GroundTreeLaver

/-! # Dense stem readings at every internal natural number -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

theorem groundUltraTree.long_node (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hU : ultrafilterOn Ω U) (hi : belongs i w) :
    ∃ u, belongs u T ∧ ∃ e, graphAt u i e := by
  have extend_at {a b u : M} (ha : belongs a w) (hu : belongs u T)
      (hf : functionGraph u b Ω) (hab : isSubset a b) :
      ∃ z, belongs z T ∧ ∃ e, graphAt z a e := by
    obtain ⟨c,hc,hc'⟩ := (hT.2 u hu).2.1.1
    obtain rfl := hf.domain_unique hc'
    rcases ((hw.member_ordinal ha).subset_iff_le (hw.member_ordinal hc)).mp hab with e|rfl
    · obtain ⟨d,_,hd,_⟩ := hf.2 a e
      exact ⟨u,hu,d,hd⟩
    obtain ⟨A,hA,h⟩ := (hT.2 u hu).2.2.2
    obtain ⟨d,hd⟩ := hU.nonempty hA
    obtain ⟨z,⟨_,_,hf',_,_,_,hze⟩,hz⟩ := h d hd
    obtain rfl := hf.domain_unique hf'
    exact ⟨z,hz,d,hze⟩
  let φ : Code 2 := exQ (belongsF 2 0 ⊓ exQ (graphAtF 2 1 3))
  have h := ground_omega_induction hw φ ![T]
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt] at h
  apply h _ _ i hi
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := hw.1.1
    obtain rfl : a = b := extensionality fun x => ⟨fun e => (ha x e).elim,fun e => (hb' x e).elim⟩
    obtain ⟨_,_,hf⟩ := (hT.2 s hT.1).2.1.1
    exact extend_at hb hT.1 hf (fun x e => (ha x e).elim)
  · rintro a ha ⟨u,hu,d,huad⟩ j hij
    obtain ⟨k,hk,hak⟩ := hw.1.2 a ha
    obtain rfl := hij.unique hak
    obtain ⟨b,hb,hf⟩ := (hT.2 u hu).2.1.1
    have hab := (show functionOn u b from ⟨_,hf⟩).domain huad
    apply extend_at hk hu hf
    intro x hx
    rcases (hij x).mp hx with h|rfl
    · exact (hw.member_ordinal hb).1 a hab x h
    · exact hab

def groundStemReads (G : Set M) (Ω w L U i e : M) : Prop :=
  ∃ T ∈ G, ∃ s, groundUltraTree Ω w L U s T ∧ graphAt s i e

namespace GroundGeneric
variable (hg : GroundGeneric P R G)
include hg

theorem ultra_stem_reads (hw : omegaSet w) (hU : ultrafilterOn Ω U)
    (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R) (hi : belongs i w) :
    ∃ e, groundStemReads G Ω w L U i e := by
  obtain ⟨D,hD⟩ := ground_separate P
    (exQ (groundUltraTreeF 0 1 2 3 6 5 ⊓ exQ (graphAtF 6 4 7))) ![Ω,w,L,U,i]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_groundUltraTree,
    realize_graphAt] at hD
  have hd : groundDense P R D := by
    refine ⟨fun T h => ((hD T).mp h).1,?_⟩
    intro T ht
    obtain ⟨s,hT⟩ := (hp T).mp ht
    obtain ⟨u,hu,e,hue⟩ := hT.long_node hw hU hi
    obtain ⟨S,hS,hST,_⟩ := hT.prune hu
    have hsp := (hp S).mpr ⟨u,hS⟩
    exact ⟨S,(hD S).mpr ⟨hsp,u,hS,e,hue⟩,(hr.at_iff S T).mpr ⟨hsp,ht,hST⟩⟩
  obtain ⟨T,hTG,hTD⟩ := hg.meet D hd
  obtain ⟨_,s,hT,e,he⟩ := (hD T).mp hTD
  exact ⟨e,T,hTG,s,hT,he⟩

theorem ultra_reading_node (hp : groundUltraTrees Ω w L U P)
    (hr : groundInclusionOrder P R) (h : groundStemReads G Ω w L U i e) (ht : T ∈ G) :
    ∃ u, belongs u T ∧ graphAt u i e := by
  obtain ⟨S,hs,s,hS,hsi⟩ := h
  obtain ⟨D,hd,hds,hdt⟩ := hg.directed hs ht
  obtain ⟨u,hD⟩ := (hp D).mp (hg.domain hd)
  exact ⟨u,((hr.at_iff D T).mp hdt).2.2 u hD.1,
    hsi.mono (hS.2 u (((hr.at_iff D S).mp hds).2.2 u hD.1)).1⟩

theorem ultra_reading_unique (hp : groundUltraTrees Ω w L U P)
    (hr : groundInclusionOrder P R) {d : M}
    (he : groundStemReads G Ω w L U i e) (hd : groundStemReads G Ω w L U i d) : e = d := by
  obtain ⟨T,ht,s,hT,hsi⟩ := hd
  obtain ⟨u,hu,hui⟩ := hg.ultra_reading_node hp hr he ht
  obtain ⟨n,_,hf⟩ := (hT.2 u hu).2.1.1
  exact (show functionOn u n from ⟨_,hf⟩).single hui (hsi.mono (hT.2 u hu).1)

end GroundGeneric
end Michael.Internal
