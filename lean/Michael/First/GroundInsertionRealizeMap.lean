module

public import Michael.First.GroundInsertionRealizePath

/-! # Compactness of the image of an internal binary map

A binary map is required to preserve agreement on each prefix.
Its range is prefix closed by an internal cluster argument, and
the digits in position i are an image of the finite words of length i+1.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {w B S X F K e o : M}

structure groundBinaryMap (w B S X F : M) : Prop where
  omega : omegaSet w
  binary : ∃ e o, isEmptySet e ∧ isSuccessor e o ∧ doubleton B e o
  source : groundFunctions S w B
  baire : baireSpace X w
  map : functionGraph F S X
  agree : ∀ b c f g m, graphAt F b f → graphAt F c g → belongs m w →
    samePrefix b c m → samePrefix f g m

variable [M ⊨ ZFC.theory]

namespace groundBinaryMap

variable (h : groundBinaryMap w B S X F) (hK : groundRange F K)

include h in
theorem output {b f : M} (hf : graphAt F b f) : functionGraph f w w :=
  (h.baire f).mp (h.map.value ((show functionOn F S from ⟨_,h.map⟩).domain hf) hf)

include h hK in
theorem closed : groundPrefixClosed K X w := by
  intro f hf happ
  let φ : Code 4 := exQ (graphAtF 0 3 4 ⊓ samePrefixF 1 4 2)
  obtain ⟨Y,hY,hY'⟩ := ground_uniformize w φ ![F,f] (by
    intro k hk
    obtain ⟨g,hg,hfg⟩ := happ k hk
    obtain ⟨b,hb⟩ := (hK g).mp hg
    refine ⟨b,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
      realize_samePrefix]
    exact ⟨g,hb,hfg⟩)
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_samePrefix] at hY'
  have hYB : ∀ k b, graphAt Y k b → functionGraph b w B := by
    intro k b hb
    obtain ⟨_,hbg,_⟩ := hY' _ _ hb
    exact (h.source b).mp ((show functionOn F S from ⟨_,h.map⟩).domain hbg)
  obtain ⟨e,o,he,ho,hB⟩ := h.binary
  obtain ⟨b,hb,hc⟩ := ground_binary_cluster h.omega
    (ground_binary_alphabet h.omega he ho hB) hY hYB
  obtain ⟨g,hg,hbg,_⟩ := h.map.2 b ((h.source b).mpr hb)
  suffices f = g by
    subst f
    exact (hK g).mpr ⟨b,hbg⟩
  apply (show functionOn f w from ⟨_,(h.baire f).mp hf⟩).ext ⟨_,(h.baire g).mp hg⟩
  intro i hi x
  obtain ⟨m,hm,hstep⟩ := h.omega.1.2 i hi
  obtain ⟨k,c,hkc,hmk,hbc⟩ := hc m hm
  obtain ⟨t,hct,hft⟩ := hY' _ _ hkc
  have him := (hstep i).mpr (.inr rfl)
  have hik := (h.omega.member_ordinal (hY.domain hkc)).1 m hmk i him
  exact (hft i hik x).trans ((h.agree b c g t m hbg hct hm hbc) i him x).symm

include h hK in
theorem digits : groundCoordinateFinite K w := by
  intro i hi
  obtain ⟨m,hm,hstep⟩ := h.omega.1.2 i hi
  obtain ⟨e,o,_,_,hB⟩ := h.binary
  obtain ⟨U,hU,_⟩ := ground_functions m B
  have hu := groundFunctions.binary_finite h.omega hB hm hU
  let φ : Code 4 := exQ (exQ (isSubsetF 2 4 ⊓ (graphAtF 0 4 5 ⊓ graphAtF 5 1 3)))
  have eq (s x : M) : φ.Realize default (Fin.snoc (Fin.snoc ![F,i] s) x) ↔
      ∃ b f, isSubset s b ∧ graphAt F b f ∧ graphAt f i x := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
      realize_isSubset]
    rfl
  obtain ⟨D,d,hd,hval⟩ := ground_function U φ ![F,i] (by
    intro s hs
    have hs' := (hU s).mp hs
    obtain ⟨b,hb,hsb⟩ := ground_extend_word h.omega ((hB e).mpr (.inl rfl)) hm hs'
    obtain ⟨f,_,hbf,_⟩ := h.map.2 b ((h.source b).mpr hb)
    obtain ⟨v,_,hv,_⟩ := (h.output hbf).2 i hi
    simp only [eq]
    refine ⟨v,⟨b,f,hsb,hbf,hv⟩,?_⟩
    rintro r ⟨c,g,hsc,hcg,hr⟩
    have hc := (h.source c).mp ((show functionOn F S from ⟨_,h.map⟩).domain hcg)
    have hbc : samePrefix b c m := by
      intro j hj a
      have hsb' : groundRestriction s b m := ⟨⟨_,hs'⟩,hsb⟩
      have hsc' : groundRestriction s c m := ⟨⟨_,hs'⟩,hsc⟩
      exact (hsb'.at_iff ⟨_,hb⟩ hj a).symm.trans (hsc'.at_iff ⟨_,hc⟩ hj a)
    exact (h.output hbf).single hi
      ((h.agree b c f g m hbf hcg hm hbc i ((hstep i).mpr (.inr rfl)) r).mpr hr) hv)
  refine ⟨D,hu.image hd,?_⟩
  intro f hf a hfa
  obtain ⟨b,hbf⟩ := (hK f).mp hf
  have hb := (h.source b).mp ((show functionOn F S from ⟨_,h.map⟩).domain hbf)
  obtain ⟨s,hs,hsub⟩ := ground_graph_restrict b m B (fun j hj => by
    obtain ⟨x,hx,hjx,_⟩ := hb.2 j (h.omega.transitive m hm j hj)
    exact ⟨x,hx,hjx⟩) (fun j hj _ _ => hb.single (h.omega.transitive m hm j hj))
  have hsU := (hU s).mpr hs
  exact hd.1.value hsU ((hval s hsU a).mpr ((eq s a).mpr ⟨b,f,hsub,hbf,hfa⟩))

include h hK in
theorem compact : isSubset K X ∧ baireCompact K X w := by
  have hsub : isSubset K X := by
    intro f hf
    obtain ⟨b,hbf⟩ := (hK f).mp hf
    exact (h.baire f).mpr (h.output hbf)
  exact ⟨hsub,(h.closed hK).compact h.omega h.baire hsub (h.digits hK)⟩

end groundBinaryMap
end Michael.Internal
