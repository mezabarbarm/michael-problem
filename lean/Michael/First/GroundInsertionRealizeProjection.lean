module

public import Michael.First.GroundInsertionRealizeTree

/-! # Positive insertion after an arbitrary projection

The final compactum consists of *all* branches of the transported
tree. At each finite level a final branch is approximated by two
distinct lifts of branches from the smaller extension. No argument
here bounds a new branch eventually by a real in the initial model.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t D J X w A d a U Z L : M} {G : Set M}

namespace GroundProjection

variable (π : GroundProjection L P R D J) (ho : forcingOrder P R t)
    (hs : forcingOrder D J X) (hg : GroundGeneric P R G)

theorem trace_checked {z : M} (hz : functionGraph z w w) :
    GroundRealTrace (hg.project ho.preorder π) hs hg ho w
      ((hg.project ho.preorder π).embed hs z) (hg.embed ho z) :=
  ⟨(hg.project ho.preorder π).embed_function hs hz,hg.embed_function ho hz,
    fun i _ j _ => ((hg.project ho.preorder π).embed_graph hs z i j).trans
      (hg.embed_graph ho z i j).symm⟩

theorem two_approximants (hw : omegaSet w)
    {C K T : (hg.project ho.preorder π).Extension hs.preorder}
    {B E V : hg.Extension ho.preorder}
    (hC : baireSpace C ((hg.project ho.preorder π).embed hs w))
    (hB : baireSpace B (hg.embed ho w))
    (hK : groundBranches K C ((hg.project ho.preorder π).embed hs w) T)
    (ht : groundCanonicalTree ((hg.project ho.preorder π).embed hs U) K T)
    (htrace : GroundSetTrace (hg.project ho.preorder π) hs hg ho U T V)
    (hE : groundBranches E B (hg.embed ho w) V)
    (hperf : ∀ f, belongs f K → ∀ m, belongs m ((hg.project ho.preorder π).embed hs w) →
      ∃ g, belongs g K ∧ samePrefix f g m ∧ g ≠ f)
    {x m : hg.Extension ho.preorder} (hx : belongs x E) (hm : belongs m (hg.embed ho w)) :
    ∃ f g r s, belongs f K ∧ belongs g K ∧
      GroundRealTrace (hg.project ho.preorder π) hs hg ho w f r ∧
      GroundRealTrace (hg.project ho.preorder π) hs hg ho w g s ∧
      samePrefix x r m ∧ samePrefix x s m ∧ r ≠ s := by
  let hq := hg.project ho.preorder π
  let _ := hq.zfc hs
  let _ := hg.zfc ho
  obtain ⟨m0,hm0,rfl⟩ := (hg.belongs_embed_iff ho m w).mp hm
  obtain ⟨u,hV,hu,hux⟩ := ((hE x).mp hx).2 _ hm
  obtain ⟨u0,hu0,rfl⟩ := (hg.belongs_embed_iff ho u U).mp (htrace.2.1 u hV)
  obtain ⟨_,f,hf,huf⟩ := (ht _).mp ((htrace.2.2 u0 hu0).mpr hV)
  obtain ⟨g,hgK,hfg,hne⟩ := hperf f hf _ ((hq.embed_mem hs m0 w).mpr hm0)
  obtain ⟨r,hfr,_⟩ := π.lift_real ho hs hg ((hC f).mp ((hK f).mp hf).1)
  obtain ⟨s,hgs,_⟩ := π.lift_real ho hs hg ((hC g).mp ((hK g).mp hgK).1)
  have hu' := hq.embed_function hs (hg.reflect_function ho hu)
  have hur := hfr.finite_subset hw hm0 (hg.reflect_function ho hu) huf
  have hus := hgs.finite_subset hw hm0 (hg.reflect_function ho hu)
    (hfg.symm.subset_graph hu' huf)
  have hxf : functionOn x (hg.embed ho w) := ⟨_,(hB x).mp ((hE x).mp hx).1⟩
  have hr : groundRestriction (hg.embed ho u0) x (hg.embed ho m0) := ⟨⟨_,hu⟩,hux⟩
  refine ⟨f,g,r,s,hf,hgK,hfr,hgs,hr.same ⟨hr.1,hur⟩ hxf ⟨_,hfr.2.1⟩,
    hr.same ⟨hr.1,hus⟩ hxf ⟨_,hgs.2.1⟩,?_⟩
  · intro hrs
    subst s
    exact hne (hgs.symm.unique hfr.symm)

theorem insertion_compact (H : groundLabelOrder w A d X D J)
    (ha : functionGraph a w w) {B : hg.Extension ho.preorder}
    (hB : baireSpace B (hg.embed ho w)) :
    ∃ E, isSubset E B ∧ baireCompact E B (hg.embed ho w) ∧ (∃ f, belongs f E) ∧
      (∀ f, belongs f E → ∀ m, belongs m (hg.embed ho w) →
        ∃ g, belongs g E ∧ samePrefix f g m ∧ g ≠ f) ∧
      (∀ f, belongs f E → ∀ i, belongs i (hg.embed ho w) →
        groundLabelBelow (hg.embed ho a) i f i) ∧
      (∀ Z, groundInsertionFamily w a Z → ∃ z, belongs z Z ∧ functionGraph z w w ∧
        groundUltraMono z ∧ ∃ f, belongs f E ∧ groundEventuallyLE (hg.embed ho z) f (hg.embed ho w)) ∧
      ∃ U, groundSequences U w w ∧ ∃ K T V,
        groundCanonicalTree ((hg.project ho.preorder π).embed H.order U) K T ∧
        GroundSetTrace (hg.project ho.preorder π) H.order hg ho U T V ∧
        groundBranches E B (hg.embed ho w) V ∧ groundFiniteLevels V (hg.embed ho w) := by
  let hq := hg.project ho.preorder π
  let _ := hq.zfc H.order
  let _ := hg.zfc ho
  obtain ⟨C,hC,_⟩ := ground_functions (hq.embed H.order w) (hq.embed H.order w)
  obtain ⟨K,hsub,_,⟨f,hf⟩,hperf,hlow,hins,_,_,_,_,_,_,hmap,hrange⟩ :=
    hq.insertion_compact H ha (C := C) hC
  obtain ⟨U,hU,_⟩ := ground_sequences w H.1.1
  obtain ⟨T,hT,hTU,hK,hfin⟩ :=
    hmap.binaryMap.tree hrange (hq.embed_sequences H.order H.1.1 hU)
  obtain ⟨V,E,htr,hE,hc,hmem⟩ :=
    π.lift_compact_tree ho H.order hg H.1.1 hC hTU hK hfin hB
  obtain ⟨g,hfg,_⟩ := π.lift_real ho H.order hg ((hC f).mp (hsub f hf))
  refine ⟨E,fun _ hx => ((hE _).mp hx).1,hc,⟨g,(hmem f g hfg).mp hf⟩,?_,?_,?_,
    U,hU,K,T,V,hT,htr,hE,htr.finiteLevels H.1.1 hfin⟩
  · intro x hx m hm
    obtain ⟨f',g',r,s,hf',hg',hr,hs,hxr,hxs,hne⟩ :=
      π.two_approximants ho H.order hg H.1.1 hC hB hK hT htr hE hperf hx hm
    by_cases h : r = x
    · exact ⟨s,(hmem _ _ hs).mp hg',hxs,fun he => hne (h.trans he.symm)⟩
    · exact ⟨r,(hmem _ _ hr).mp hf',hxr,h⟩
  · intro x hx i hi u v hu hv
    obtain ⟨m,hm,hstep⟩ := (hg.embed_omega ho H.1.1).1.2 i hi
    obtain ⟨f',_,r,_,hf',_,hr,_,hxr,_,_⟩ :=
      π.two_approximants ho H.order hg H.1.1 hC hB hK hT htr hE hperf hx hm
    obtain ⟨e,_,he⟩ := H.1.1.1.1
    have h : groundLeFrom (hq.embed H.order a) f' (hq.embed H.order e) (hq.embed H.order w) :=
      fun j hj _ => hlow f' hf' j hj
    have h' := (π.trace_checked ho H.order hg ha).leFrom hr h
    exact h' i hi (hg.embed_empty ho he i) u v hu ((hxr i ((hstep i).mpr (.inr rfl)) v).mp hv)
  · intro Z hZ
    obtain ⟨z,hz,hzf,hmono,f',hf',hle⟩ := hins Z hZ
    obtain ⟨g',hr,_⟩ := π.lift_real ho H.order hg ((hC f').mp (hsub f' hf'))
    exact ⟨z,hz,hzf,hmono,g',(hmem f' g' hr).mp hf',
      ((π.trace_checked ho H.order hg hzf).eventually_iff hr).mp hle⟩

end GroundProjection
end Michael.Internal
