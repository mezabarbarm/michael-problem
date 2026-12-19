module

public import Michael.Forcing.GroundProper
public import Michael.Forcing.GroundPredense

/-!
# Extending the operation family and building masters

A unary assignment of countably many outputs is encoded using length
one tuples. This gives properness from the countable chain condition
and allows a given proper order to accommodate additional tests.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R w K U E A D F G p : M}

theorem groundOpSmall.combine (hw : omegaSet w)
    (hf : groundOpSmall w A F) (hg : groundOpSmall w A G) :
    ∃ H, groundOpSmall w A H ∧ ∀ V, groundOpClosed w H V →
      groundOpClosed w F V ∧ groundOpClosed w G V := by
  obtain ⟨H,hH⟩ := ground_union₂ F G
  have eq (t y : M) : graphAt H t y ↔ graphAt F t y ∨ graphAt G t y := by
    obtain ⟨d,hd⟩ := pairCode_exists t y
    rw [graphAt_iff hd,graphAt_iff hd,graphAt_iff hd,hH]
  refine ⟨H,?_,fun V h => ⟨fun t ht y hy => h t ht y ((eq t y).mpr (.inl hy)),
    fun t ht y hy => h t ht y ((eq t y).mpr (.inr hy))⟩⟩
  intro t ht
  obtain ⟨B,hb,hb'⟩ := hf t ht
  obtain ⟨C,hc,hc'⟩ := hg t ht
  obtain ⟨Y,hy⟩ := ground_union₂ B C
  refine ⟨Y,embeds_union_omega hw hb hc (fun y h => (hy y).mp h),?_⟩
  intro y h
  rcases (eq t y).mp h with h|h
  · exact ⟨(hb' y h).1,(hy y).mpr (.inl (hb' y h).2)⟩
  · exact ⟨(hc' y h).1,(hy y).mpr (.inr (hc' y h).2)⟩

theorem groundOpSmall.unary (hw : omegaSet w) (hf : functionOn F D)
    (hc : ∀ x U, graphAt F x U → embeds U w ∧ isSubset U A) :
    ∃ G, groundOpSmall w A G ∧ ∀ V, isSubset V A → groundOpClosed w G V →
      ∀ x, belongs x V → ∀ U, graphAt F x U → isSubset U V := by
  obtain ⟨z,hz,hz'⟩ := hw.1.1
  let r := fun t y => ∃ x B, graphAt t z x ∧ graphAt F x B ∧ belongs y B
  let φ : Code 4 := exQ (exQ (graphAtF 2 0 4 ⊓ (graphAtF 1 4 5 ⊓ belongsF 3 5)))
  have eq (t y : M) : φ.Realize default (Fin.snoc (Fin.snoc ![z,F] t) y) ↔ r t y := by
    simp only [φ,r,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs]
    rfl
  obtain ⟨G,hG,he⟩ := groundOpSmall.of_formula hw A φ ![z,F] r eq (by
    rintro t ⟨i,_,ht⟩
    by_cases h : ∃ x B, graphAt t z x ∧ graphAt F x B
    · obtain ⟨x,B,hx,hB⟩ := h
      obtain ⟨hb,hsub⟩ := hc x B hB
      refine ⟨B,hb,?_⟩
      rintro y ⟨x',B',hx',hB',hy⟩
      obtain rfl := (show functionOn t i from ⟨A,ht⟩).single hx hx'
      obtain rfl := hf.single hB hB'
      exact ⟨hsub y hy,hy⟩
    · refine ⟨z,embeds.subset (hw.transitive _ hz),?_⟩
      rintro y ⟨x,B,hx,hB,_⟩
      exact (h ⟨x,B,hx,hB⟩).elim)
  refine ⟨G,hG,fun V hV hclosed x hx U hU y hy => ?_⟩
  obtain ⟨s,hs,hs'⟩ := hw.1.2 z hz
  obtain ⟨t,ht,ht'⟩ := ground_definable_function s V (sameF 2 0) ![x] (fun _ y => y = x)
    (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨x,rfl,fun _ e => e⟩)
    (fun _ _ _ e => e.symm ▸ hx)
  have htv : groundFiniteSequence t V w := ⟨s,hs,ht⟩
  exact hclosed t htv y ((he t (htv.widen hV) y).mpr
    ⟨x,U,(ht' z ((hs' z).mpr (.inr rfl)) x).mpr rfl,hU,hy⟩)

/-- An internal ccc order has every condition as a master for the
closed sets of the appropriate operation. -/
theorem groundChainBound.proper (h : groundChainBound P R w)
    (hw : omegaSet w) (ho : preorderOn P R) : groundProper P R w := by
  obtain ⟨A,hA,_⟩ := ground_parameters P R
  obtain ⟨D,hD⟩ := ground_dense_sets P R
  obtain ⟨F,hF,he⟩ := ground_uniformize D
    (groundPredenseF 0 2 3 ⊓ embedsF 3 1) ![R,w] (by
      intro d hd
      simp only [BoundedFormula.realize_inf,realize_groundPredense,realize_embeds]
      exact h.predense ho ((hD d).mp hd).1)
  have eq (d B) (hd : graphAt F d B) : groundPredense R d B ∧ embeds B w := by
    have h' := he d B hd
    simp only [BoundedFormula.realize_inf,realize_groundPredense,realize_embeds] at h'
    exact h'
  obtain ⟨G,hG,hg⟩ := groundOpSmall.unary (A := A) hw hF (by
    intro d B hd
    obtain ⟨hb,hc⟩ := eq d B hd
    have hdd := (hD d).mp (hF.domain hd)
    exact ⟨hc,fun y hy => hA.1 _ (hdd.1 _ (hb.1 _ hy))⟩)
  refine ⟨A,G,hA,hG,fun V hv _ hcl p hp _ => ⟨p,ho.1 _ hp,?_⟩⟩
  intro d hd hden r hr
  obtain ⟨B,hB,_⟩ := hF.entry ((hD d).mpr hden)
  have sub := hg V hv hcl d hd B hB
  obtain ⟨s,hs,hsr⟩ := hden.2 r (ho.2.1 _ _ hr).1
  obtain ⟨u,hu,t,hts,htu⟩ := (eq d B hB).1.2 _ hs
  exact ⟨u,sub u hu,(eq d B hB).1.1 _ hu,t,ho.2.2 _ _ _ hts hsr,htu⟩

theorem groundProper.masters (h : groundProper P R w) (hw : omegaSet w) :
    groundMasterSupply P R w := by
  obtain ⟨A,F,hA,hF,hproper⟩ := h
  intro p hp E he hd
  obtain ⟨S,hS⟩ := doubleton_exists p p
  obtain ⟨U,hU⟩ := ground_union₂ E S
  have hu (x : M) : belongs x U ↔ belongs x E ∨ x = p :=
    (hU x).trans (or_congr_right (singleton_iff.mpr hS x))
  have sub : isSubset U A := by
    intro x hx
    rcases (hu x).mp hx with h|rfl
    · exact hA.2 _ (hd _ h)
    exact hA.1 _ hp
  obtain ⟨V,hv,hv',hc,hcl⟩ := hF.close hw sub
    (hw.indexSize.adjoin he (fun _ h => (hu _).mp h))
  obtain ⟨q,hq,hm⟩ := hproper V hv' hc hcl p hp (hv p ((hu p).mpr (.inr rfl)))
  exact ⟨q,V,hq,hc,hm.master hd (fun x hx => hv x ((hu x).mpr (.inl hx)))⟩

theorem groundProper.capture (h : groundProper P R w)
    (ho : preorderOn P R) (hw : omegaSet w) (hk : groundHartogs w K) :
    groundCountableCapture P R w K := (h.masters hw).countable_capture ho hw hk

end Michael.Internal
