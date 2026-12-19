module

public import Michael.First.GroundInsertionOldAddresses

/-! # Transferring a simultaneous label majorant to output digits

The index d need not preserve lengths or order. First bound the
indices of all words through length i+1, then bound the old labels
on that initial block. Doubling the resulting strict upper bound
absorbs both possible parity bits. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w A d X D R a I r m L L' x y z t b : M} {G : Set M}

theorem groundDoubling.agree_at (hw : omegaSet w)
    (h : groundDoubling w L) (h' : groundDoubling w L')
    (hm : belongs m w) (hx : graphAt L m x) (hy : graphAt L' m y) : x = y := by
  let φ : Code 3 := allQ (allQ (impQ (graphAtF 0 2 3) (impQ (graphAtF 1 2 4) (sameF 3 4))))
  have hInd := ground_omega_induction hw φ ![L,L']
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_graphAt,realize_same] at hInd
  change (∀ i, isEmptySet i → ∀ v u, graphAt L i v → graphAt L' i u → v = u) → (∀ i, belongs i w → (∀ v u, graphAt L i v → graphAt L' i u → v = u) → ∀ j, isSuccessor i j → ∀ v u, graphAt L j v → graphAt L' j u → v = u) → ∀ i, belongs i w → ∀ v u, graphAt L i v → graphAt L' i u → v = u at hInd
  apply hInd _ _ m hm x y hx hy
  · intro i hi v u hv hu
    exact ((h.2 i v hv).zero hi).unique ((h'.2 i u hu).zero hi)
  · intro i hi ih j hs v u hv hu
    obtain ⟨l,hl,hij⟩ := hw.1.2 i hi
    obtain rfl := hs.unique hij
    obtain ⟨c,k,hc,hk,hv'⟩ := (h.2 j v hv).successor hw hl hs
    obtain ⟨c',k',hc',hk',hu'⟩ := (h'.2 j u hu).successor hw hl hs
    obtain rfl := ih c c' hc hc'
    obtain rfl := hk.unique hk'
    exact hv'.unique hu'

theorem GroundGeneric.embed_doubling (hg : GroundGeneric D R G) (ho : forcingOrder D R X)
    (h : groundDoubling w L) : groundDoubling (hg.embed ho w) (hg.embed ho L) := by
  refine ⟨hg.embed_function ho h.1,?_⟩
  intro i v hv
  obtain ⟨i,v,hv0,rfl,rfl⟩ := (hg.graph_embed_iff ho L i v).mp hv
  rcases h.2 i v hv0 with ⟨he,he'⟩ | ⟨j,c,k,hji,hc,hk,hv'⟩
  · exact .inl ⟨hg.embed_empty ho he,hg.embed_empty ho he'⟩
  · exact .inr ⟨_,_,_,hg.embed_successor ho hji,(hg.embed_graph ho L j c).mpr hc,
      hg.embed_successor ho hk,hg.embed_successor ho hv'⟩

theorem groundEmit.upper (hw : omegaSet w) (h : groundDoubling w L)
    (he : groundEmit L x y b z) (hm : belongs m w)
    (hx : belongs x m) (hy : belongs y m) (ht : graphAt L m t) : isSubset z t := by
  obtain ⟨p,v,hp,hv,ha⟩ := he
  have hpm := hp.typed hx hy
  apply (hw.member_ordinal (h.1.value hm ht)).1 z
  rcases ha with ⟨_,rfl⟩ | ⟨_,hs⟩
  · exact h.strictMono hw hm hpm hv ht
  · exact h.separated hw hm p v t z hpm hv ht hs

theorem groundLabelSpace.output_bounds (H : groundLabelSpace w A d X)
    (ha : functionGraph a w w) (hr : functionGraph r w w) (hL : groundDoubling w L) :
    ∃ h, functionGraph h w w ∧ ∀ i t, graphAt h i t →
      ∃ j l m p, isSuccessor i j ∧ groundLabelBound d j l ∧
        groundValuesBound r l m ∧ belongs m w ∧ graphAt a i p ∧ belongs p m ∧ graphAt L m t := by
  let φ : Code 7 := exQ (exQ (exQ (exQ (isSuccessorF 5 7 ⊓ (groundLabelBoundF 0 7 8 ⊓
    (groundValuesBoundF 1 8 9 ⊓ (belongsF 9 2 ⊓ (graphAtF 3 5 10 ⊓
      (belongsF 10 9 ⊓ graphAtF 4 9 6)))))))))
  obtain ⟨h,hh,he⟩ := ground_uniformize w φ ![d,r,w,a,L] (by
    intro i hi
    obtain ⟨j,hj,hij⟩ := H.1.1.2 i hi
    obtain ⟨l,hl,hbound⟩ := H.bound hj
    obtain ⟨q,hq,hq'⟩ := (groundFinite.omega_member hl).values_bounded_on H.1 hr
      (H.1.transitive l hl)
    obtain ⟨p,hp,hap,_⟩ := ha.2 i hi
    obtain ⟨m,hm,hqm,hpm⟩ := H.1.bound_step hq hp
    obtain ⟨t,_,ht,_⟩ := hL.1.2 m hm
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_isSuccessor,
      realize_groundLabelBound,realize_groundValuesBound,realize_belongs,realize_graphAt]
    exact ⟨t,j,l,m,p,hij,hbound,fun k c hk hc => hqm c (hq' k c hk hc),hm,hap,hpm,ht⟩)
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_isSuccessor,
    realize_groundLabelBound,realize_groundValuesBound,realize_belongs,realize_graphAt] at he
  refine ⟨h,hh.bounded_by ?_,he⟩
  intro i t ht
  obtain ⟨_,_,_,_,_,_,_,hm,_,_,ht'⟩ := he i t ht
  exact hL.1.value hm ht'

/-- The single r bounds the labels at every address passing I. We do
not require it to bound the labels at any other address. -/
theorem GroundGeneric.old_output_majorant (hg : GroundGeneric D R G)
    (H : groundLabelOrder w A d X D R)
    {C y B W S F : hg.Extension H.order.preorder}
    (hmap : groundOutputMap (hg.embed H.order w) (hg.embed H.order A) B (hg.embed H.order d)
      C W (hg.embed H.order a) y S F)
    (hr : functionGraph r w w)
    (hbound : ∀ s k, graphAt d s k → groundAddressPasses I s →
      groundLabelBelow y (hg.embed H.order k) (hg.embed H.order r) (hg.embed H.order k)) :
    ∃ h, functionGraph h w w ∧ ∀ b f, graphAt F b f →
      (∀ s, isSubset (hg.embed H.order s) b → groundAddressPasses I s) →
      ∀ i, belongs i (hg.embed H.order w) → groundLabelBelow f i (hg.embed H.order h) i := by
  let _ := hg.zfc H.order
  obtain ⟨L,hL⟩ := ground_doubling H.1.1
  obtain ⟨h,hh,he⟩ := H.1.output_bounds (hg.reflect_function H.order hmap.coding.parameter) hr hL
  refine ⟨h,hh,?_⟩
  intro b f hbf hpass i hi z t hz ht
  obtain ⟨i,t,hit,rfl,rfl⟩ := (hg.graph_embed_iff H.order h i t).mp ht
  obtain ⟨j,l,m,p,hij,hjl,hval,hm,hap,hpm,hmt⟩ := he i t hit
  obtain ⟨s,k,p',q,u,⟨j',hij',hs⟩,hsk,hap',hyq,_,hemit⟩ := hmap.digit b f hbf _ _ hz
  obtain ⟨s,k,hsk0,rfl,rfl⟩ := (hg.graph_embed_iff H.order d s k).mp hsk
  obtain rfl := hij'.unique (hg.embed_successor H.order hij)
  obtain ⟨j0,_,B0,hs0⟩ := H.1.address (H.1.indexDomain.domain hsk0)
  obtain ⟨_,hs'⟩ := hs.1
  have hjeq := hg.embed_injective H.order (hs'.domain_unique (hg.embed_function H.order hs0))
  subst j0
  have hkl := hjl s j k hsk0 ⟨_,hs0⟩ (fun _ hx => hx)
  have hkw := H.1.index.1.value (H.1.indexDomain.domain hsk0) hsk0
  obtain ⟨c,_,hrc,_⟩ := hr.2 k hkw
  have hqc := hbound s k hsk0 (hpass s hs.2) q _ hyq ((hg.embed_graph H.order r k c).mpr hrc)
  have hcm := (hg.embed_mem H.order c m).mpr (hval k c hkl hrc)
  have hm' := (hg.embed_mem H.order m w).mpr hm
  have hwm := hmap.binaryMap.omega
  have hqm : belongs q (hg.embed H.order m) := by
    have hqw := hmap.coding.label.value ((hg.embed_mem H.order k w).mpr hkw) hyq
    rcases ((hwm.member_ordinal hqw).subset_iff_le
      (hwm.member_ordinal (hwm.transitive _ hm' _ hcm))).mp hqc with hq | hq
    · exact (hwm.member_ordinal hm').1 _ hcm _ hq
    · exact hq.symm ▸ hcm
  have hp'eq := hmap.coding.parameter.single hi hap' ((hg.embed_graph H.order a i p).mpr hap)
  subst p'
  obtain ⟨t',_,ht',_⟩ := hmap.coding.double.1.2 _ hm'
  obtain rfl := hmap.coding.double.agree_at hwm (hg.embed_doubling H.order hL)
    hm' ht' ((hg.embed_graph H.order L m t).mpr hmt)
  exact hemit.upper hwm hmap.coding.double hm' ((hg.embed_mem H.order p m).mpr hpm) hqm ht'

end Michael.Internal
