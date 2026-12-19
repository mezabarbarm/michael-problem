module

public import Michael.Forcing.GroundRelativeLaverPredensityMaster
public import Michael.Forcing.GroundRelativeLaverProjection

/-!
# Relational requests may be outside the hull

F need not be functional, nor an element of U. Its values are in U.
A single master above the prescribed prefix still meets the request
densely while retaining the prefix tag. No separativity is needed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


def groundLocalRequest (R S π U p F : M) : Prop :=
  (∀ a x, graphAt F a x → belongs x U ∧ belongs x S ∧ ∃ b, graphAt π x b ∧ graphAt R a b) ∧
  ∀ a, graphAt R a p → ∃ b x, graphAt R b a ∧ graphAt F b x

def groundLocalAdvance (P R S L π U : M) : Prop :=
  ∀ p, belongs p P → groundMasterOn P R U p → ∀ F, groundLocalRequest R S π U p F →
    ∃ s, graphAt π s p ∧ groundMasterOn S L U s ∧
      ∀ r, graphAt L r s → ∃ z a b x, graphAt L z r ∧ graphAt π z a ∧
        graphAt R a b ∧ graphAt F b x ∧ graphAt L z x

variable [Countable M]

theorem groundLocalRequest.select {F : M} (h : groundLocalRequest R S π U p F)
    (ho : forcingOrder P R b) (hp : belongs p P) :
    ∃ N : GroundName P, ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      ∃ a x, a ∈ G ∧ graphAt F a x ∧ hg.interpret ho.preorder N = hg.embed ho x := by
  obtain ⟨D,hD⟩ := ground_separate P (exQ (graphAtF 0 1 2)) ![F]
  simp only [exQ,BoundedFormula.realize_ex,realize_graphAt] at hD
  obtain ⟨J,hJ⟩ := ho.filter_name
  let v : Fin 2 → GroundName P := ![ho.check F,J]
  let φ : Code 3 := exQ (belongsF 3 1 ⊓ graphAtF 0 3 2)
  obtain ⟨N,hN⟩ := groundMaximum_generics ho.preorder hp φ v (by
    intro G hg hpg
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    obtain ⟨a,hag,had⟩ := hg.local_meet ho.preorder hpg D (by
      intro a _ hap
      obtain ⟨d,x,hda,hdx⟩ := h.2 a hap
      exact ⟨d,hda,(hD d).mpr ⟨(ho.2.1 _ _ hda).1,x,hdx⟩⟩)
    obtain ⟨_,x,hax⟩ := (hD a).mp had
    exact ⟨hg.embed ho x,hg.embed ho a,(hJ G hg a).mpr hag,(hg.embed_graph ho F a x).mpr hax⟩)
  refine ⟨N,?_⟩
  intro G hg hpg
  have e := hN G hg hpg
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,realize_graphAt] at e
  obtain ⟨a,ha,he⟩ := e
  change graphAt (hg.embed ho F) a (hg.interpret ho.preorder N) at he
  obtain ⟨d,x,hdx,rfl,eq⟩ := (hg.graph_embed_iff ho F a _).mp he
  exact ⟨d,x,(hJ G hg d).mp ha,hdx,eq⟩

theorem groundNamedAdvance.local_advance {ho : forcingOrder P R b}
    (h : groundNamedAdvance ho S L π U) (hπ : GroundProjection π S L P R)
    (hl : preorderOn S L) : groundLocalAdvance P R S L π U := by
  intro p hp hm F hf
  obtain ⟨N,hN⟩ := hf.select ho hp
  obtain ⟨s,hsp,hs,hr⟩ := h p hp hm N (by
    intro G hg hpg
    obtain ⟨a,x,hag,hax,he⟩ := hN G hg hpg
    obtain ⟨hxu,hxs,d,hxd,had⟩ := hf.1 a x hax
    exact ⟨x,hxu,hxs,he,d,hg.upward hag had,hxd⟩)
  refine ⟨s,hsp,hs,?_⟩
  intro r hrs
  obtain ⟨a,ha,hra,_⟩ := hπ.graph.2 r (hl.2.1 _ _ hrs).1
  obtain ⟨G,hag,hg⟩ := exists_groundGeneric ho.preorder ha
  obtain ⟨d,x,hdg,hdx,he⟩ := hN G hg (hg.upward hag (hπ.mono hra hsp hrs))
  obtain ⟨c,hcg,hca,hcd⟩ := hg.directed hag hdg
  obtain ⟨t,htr,htc⟩ := hπ.lift hra hca
  obtain ⟨z,hzt,hzx⟩ := hr t c (hl.2.2 _ _ _ htr hrs) htc G hg hcg x he
  obtain ⟨u,_,hzu,_⟩ := hπ.graph.2 z (hl.2.1 _ _ hzt).1
  exact ⟨z,u,d,x,hl.2.2 _ _ _ hzt htr,hzu,ho.2.2.1 _ _ _ (hπ.mono hzu htc hzt) hcd,hdx,hzx⟩

theorem groundTwoStep.local_advance (h : groundTwoStep P R S L Q Z m π A)
    (ho : forcingOrder P R b) (hw : omegaSet w)
    (hb : groundParameters P R B) (hsB : isSubset S B)
    (hsb : ∀ D, isSubset D S → belongs D B)
    (hp : ∀ (G : Set M) (hg : GroundGeneric P R G),
      groundProper (hg.interpret ho.preorder ⟨Q,h.order.1⟩)
        (hg.interpret ho.preorder ⟨Z,h.order.2.1⟩) (hg.embed ho w)) :
    groundClosedSets w B (groundLocalAdvance P R S L π) := by
  apply (h.named_advance ho hw hb hsB hsb hp).imp
  exact fun U _ _ H => H.local_advance h.projection h.preorder

end Michael.Internal
