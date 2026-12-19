module

public import Michael.First.GroundInsertionRealizeCompact
public import Michael.Forcing.GroundCompactTrace

/-! # Canonical tree of an internal binary image

The level m is an internal image of the full binary words of length m.
The branches in the original model are exactly the range of the map.
The code, unlike the original family of branches, can be used in a
larger extension.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w B S X F K U T m f g b c s r : M}

def groundCanonicalTree (U K T : M) : Prop :=
  ∀ s, belongs s T ↔ belongs s U ∧ ∃ f, belongs f K ∧ isSubset s f

theorem ground_real_initial (hw : omegaSet w) (hf : functionGraph f w B)
    (hm : belongs m w) :
    ∃ s, functionGraph s m B ∧ isSubset s f :=
  ground_graph_restrict f m B (fun i hi => by
    obtain ⟨x,hx,hfx,_⟩ := hf.2 i (hw.transitive m hm i hi)
    exact ⟨x,hx,hfx⟩) (fun i hi _ _ => hf.single (hw.transitive m hm i hi))

theorem groundRestriction.same (hsf : groundRestriction s f m)
    (hsg : groundRestriction s g m) (hf : functionOn f w) (hg : functionOn g w) :
    samePrefix f g m :=
  fun i hi x => (hsf.at_iff hf hi x).symm.trans (hsg.at_iff hg hi x)

theorem groundBinaryMap.tree_levels (h : groundBinaryMap w B S X F)
    (hK : groundRange F K) (hT : groundCanonicalTree U K T) :
    groundFiniteLevels T w := by
  intro m hm
  obtain ⟨D,hD,_⟩ := ground_tree_level T m w
  obtain ⟨e,o,_,_,hB⟩ := h.binary
  obtain ⟨V,hV,_⟩ := ground_functions m B
  have hfin := groundFunctions.binary_finite h.omega hB hm hV
  have hfon : functionOn F S := ⟨_,h.map⟩
  let φ : Code 4 := exQ (exQ (isSubsetF 2 4 ⊓ (graphAtF 0 4 5 ⊓ groundRestrictionF 3 5 1)))
  have eq (s t : M) : φ.Realize default (Fin.snoc (Fin.snoc ![F,m] s) t) ↔
      ∃ b f, isSubset s b ∧ graphAt F b f ∧ groundRestriction t f m := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_isSubset,realize_graphAt,realize_groundRestriction]
    rfl
  obtain ⟨E,L,hL,hval⟩ := ground_function V φ ![F,m] (by
    intro s hs
    have hs' := (hV s).mp hs
    obtain ⟨b,hb,hsb⟩ := ground_extend_word h.omega ((hB e).mpr (.inl rfl)) hm hs'
    obtain ⟨f,_,hbf,_⟩ := h.map.2 b ((h.source b).mpr hb)
    obtain ⟨t,ht,htf⟩ := ground_real_initial h.omega (h.output hbf) hm
    simp only [eq]
    refine ⟨t,⟨b,f,hsb,hbf,⟨_,ht⟩,htf⟩,?_⟩
    rintro u ⟨c,g,hsc,hcg,hu⟩
    have hc := (h.source c).mp (hfon.domain hcg)
    have hsb' : groundRestriction s b m := ⟨⟨_,hs'⟩,hsb⟩
    have hbc := hsb'.same ⟨hsb'.1,hsc⟩ ⟨_,hb⟩ ⟨_,hc⟩
    have hfg := h.agree _ _ _ _ _ hbf hcg hm hbc
    exact hu.unique ⟨_,h.output hcg⟩ ⟨⟨_,ht⟩,hfg.symm.subset_graph ht htf⟩)
  refine ⟨D,hD,(hfin.image hL).of_subset ?_⟩
  intro t ht
  obtain ⟨htT,htf⟩ := (hD t).mp ht
  obtain ⟨_,f,hf,ht'⟩ := (hT t).mp htT
  obtain ⟨b,hbf⟩ := (hK f).mp hf
  obtain ⟨s,hs,hsb⟩ := ground_real_initial h.omega ((h.source b).mp (hfon.domain hbf)) hm
  exact hL.1.value ((hV s).mpr hs) ((hval s ((hV s).mpr hs) t).mpr
    ((eq s t).mpr ⟨b,f,hsb,hbf,⟨_,htf⟩,ht'⟩))

theorem groundBinaryMap.tree (h : groundBinaryMap w B S X F) (hK : groundRange F K)
    (hU : groundSequences U w w) :
    ∃ T, groundCanonicalTree U K T ∧ isSubset T U ∧ groundBranches K X w T ∧
      groundFiniteLevels T w := by
  obtain ⟨T,hT⟩ := ground_separate U (exQ (belongsF 2 0 ⊓ isSubsetF 1 2)) ![K]
  have ht : groundCanonicalTree U K T := by
    intro s
    simp only [hT,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_isSubset]
    rfl
  have hsub := (h.compact hK).1
  refine ⟨T,ht,fun _ hx => ((ht _).mp hx).1,?_,h.tree_levels hK ht⟩
  intro f
  constructor
  · intro hf
    refine ⟨hsub f hf,fun m hm => ?_⟩
    obtain ⟨s,hs,hsf⟩ := ground_real_initial h.omega ((h.baire f).mp (hsub f hf)) hm
    exact ⟨s,(ht s).mpr ⟨(hU s).mpr ⟨m,hm,hs⟩,f,hf,hsf⟩,hs,hsf⟩
  · rintro ⟨hf,hbranch⟩
    apply h.closed hK f hf
    intro m hm
    obtain ⟨s,hst,hs,hsf⟩ := hbranch m hm
    obtain ⟨_,g,hg,hsg⟩ := (ht s).mp hst
    have hr : groundRestriction s f m := ⟨⟨_,hs⟩,hsf⟩
    exact ⟨g,hg,hr.same ⟨hr.1,hsg⟩ ⟨_,(h.baire f).mp hf⟩
      ⟨_,(h.baire g).mp (hsub g hg)⟩⟩

end Michael.Internal
