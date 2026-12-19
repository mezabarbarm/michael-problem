module

public import Michael.Forcing.GroundFactorCapture
public import Michael.First.GroundInsertionOldOmission

/-!
# Compact insertion via the actual quotient

Adapt the branch and tree arguments of GroundInsertionListsCapture
and GroundInsertionListsBounded to capture in a single extension.
The quotient is the old poset restricted to those conditions whose
projection belongs to the given generic; no uniform relative Laver
hypothesis or old-list hypothesis is used.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t D J X w A d a U L : M} {G H : Set M}


namespace GroundProjection

variable [Countable M]

theorem capture_branch_of_factor_laver (π : GroundProjection L P R D J)
    (ho : forcingOrder P R t) (hs : forcingOrder D J X) (hg : GroundGeneric P R G)
    (hl : (hg.project ho.preorder π).hasFactorLaver hs L P R w)
    {T g : (hg.project ho.preorder π).Extension hs.preorder}
    {B E V x : hg.Extension ho.preorder}
    (htrace : GroundSetTrace (hg.project ho.preorder π) hs hg ho U T V)
    (hE : groundBranches E B (hg.embed ho w) V)
    (hfin : groundFiniteLevels T ((hg.project ho.preorder π).embed hs w))
    (hx : belongs x E) (hw : groundWidth ((hg.project ho.preorder π).embed hs w) g) :
    let hq := hg.project ho.preorder π
    ∃ Y, groundSlalom (hq.embed hs w) g Y ∧ GroundListTrace hq hs hg ho w Y x := by
  let hq := hg.project ho.preorder π
  let _ := hq.zfc hs
  let _ := hg.zfc ho
  obtain ⟨f,hf,he⟩ := ground_uniformize (hg.embed ho w)
    (belongsF 4 0 ⊓ (functionGraphF 4 3 1 ⊓ isSubsetF 4 2)) ![V,hg.embed ho w,x] (by
      intro i hi
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_functionGraph,realize_isSubset]
      exact ((hE x).mp hx).2 i hi)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_functionGraph,realize_isSubset] at he
  change ∀ i u, graphAt f i u → belongs u V ∧ functionGraph u i (hg.embed ho w) ∧ isSubset u x at he
  obtain ⟨f,rfl⟩ := hg.interpret_surjective ho.preorder f
  obtain ⟨T',hT'⟩ := hq.interpret_surjective hs.preorder T
  obtain ⟨V',hV'⟩ := π.lift_trace ho hs U T'
  have eq : V = hg.interpret ho.preorder V' := by
    apply htrace.unique
    refine ⟨htrace.1,(hV' hg).1,?_⟩
    intro u hu
    rw [← hT']
    exact ((hV' hg).2 u hu).symm
  let ψ : Code 3 := allQ (allQ (impQ (graphAtF 0 3 4)
    (belongsF 4 1 ⊓ functionGraphF 4 3 2)))
  let v : Fin 3 → GroundName P := ![f,V',ho.check w]
  obtain ⟨p,hp,hp'⟩ := (hg.truth ho.preorder ψ v).mp (by
    simp only [ψ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_graphAt,realize_belongs,realize_functionGraph]
    intro i u hu
    have heq : belongs u (hg.interpret ho.preorder V') := eq ▸ (he i u hu).1
    exact ⟨heq,(he i u hu).2.1⟩)
  obtain ⟨q,hqG,hqf⟩ := (hg.function_iff ho f w U).mp
    (hf.bounded_by (fun i u hu => htrace.2.1 u (he i u hu).1))
  obtain ⟨s,hsG,hsp,hsq⟩ := hg.directed hp hqG
  have hsf : ho.forcesFunction s f w U :=
    groundForces.strengthen (φ := functionGraphF (0 : Fin 3) 1 2)
      (v := ![f.val,(ho.check w).val,(ho.check U).val]) hqf ho.preorder hsq
  obtain ⟨Y,hY,hcap⟩ := hg.factor_laver_function ho π hl hsG hsf g hw (by
    dsimp only
    intro i hi
    obtain ⟨A,hA,hAfin⟩ := hfin _ ((hq.embed_mem hs i w).mpr hi)
    refine ⟨A,hAfin,?_⟩
    intro d a u hda ha hds hu hdec
    apply (hA _).mpr
    let φ : Code 4 := belongsF 0 1 ⊓ functionGraphF 0 2 3
    let z : Fin 4 → GroundName D := ![hs.check u,T',hs.check i,hs.check w]
    have ht := π.descend_formula ho hs hda φ z (by
      intro F hj hd
      have hrel := (hj.truth ho.preorder ψ v).mpr
        ⟨p,hj.upward (hj.upward hd hds) hsp,hp'⟩
      simp only [ψ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
        BoundedFormula.realize_inf,realize_graphAt,realize_belongs,realize_functionGraph] at hrel
      obtain ⟨huV,huf⟩ := hrel _ _ ((hj.value_iff ho f i u).mpr ⟨d,hd,hdec⟩)
      simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_functionGraph]
      exact ⟨((hV' hj).2 u hu).mp huV,(hj.project ho.preorder π).embed_function hs
        (hj.reflect_function ho huf)⟩) hq ha
    simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_functionGraph] at ht
    rw [← hT']
    exact ht)
  refine ⟨Y,hY,?_⟩
  intro i hi
  obtain ⟨u,hu,_⟩ := hf.entry ((hg.embed_mem ho i w).mpr hi)
  obtain ⟨huV,huf,hux⟩ := he _ _ hu
  obtain ⟨u,_,rfl⟩ := (hg.belongs_embed_iff ho u U).mp (htrace.2.1 u huV)
  obtain ⟨A,hA,_⟩ := hY.1.entry ((hq.embed_mem hs i w).mpr hi)
  exact ⟨u,hg.reflect_function ho huf,hux,A,hA,hcap i u hu A hA⟩

variable (π : GroundProjection L P R D J) (ho : forcingOrder P R t)
    (hs : forcingOrder D J X) (hg : GroundGeneric P R G)

theorem bounded_branch_of_factor_laver (hl : (hg.project ho.preorder π).hasFactorLaver hs L P R w) (hw : omegaSet w)
    {C K T : (hg.project ho.preorder π).Extension hs.preorder}
    {B E V x : hg.Extension ho.preorder}
    (hC : baireSpace C ((hg.project ho.preorder π).embed hs w))
    (hB : baireSpace B (hg.embed ho w))
    (hK : groundBranches K C ((hg.project ho.preorder π).embed hs w) T)
    (ht : groundCanonicalTree ((hg.project ho.preorder π).embed hs U) K T)
    (htrace : GroundSetTrace (hg.project ho.preorder π) hs hg ho U T V)
    (hE : groundBranches E B (hg.embed ho w) V)
    (hfin : groundFiniteLevels T ((hg.project ho.preorder π).embed hs w))
    (hold : (hg.project ho.preorder π).oldListBound hs w K) (hx : belongs x E) :
    ∃ h, functionGraph h w w ∧ ∀ i, belongs i (hg.embed ho w) →
      groundLabelBelow x i (hg.embed ho h) i := by
  obtain ⟨g,hg',hlist⟩ := hold
  obtain ⟨Y,hY,hcap⟩ := π.capture_branch_of_factor_laver ho hs hg hl htrace hE hfin hx hg'
  obtain ⟨h,hh,hbound⟩ := hlist Y hY
  exact ⟨h,hh,hcap.bound hw hC hB hK ht htrace hE hfin hx hh hbound⟩


theorem insertion_compact_of_factor_laver (H : groundLabelOrder w A d X D J)
    (hl : (hg.project ho.preorder π).hasFactorLaver H.order L P R w)
    (ha : functionGraph a w w) {B : hg.Extension ho.preorder}
    (hB : baireSpace B (hg.embed ho w)) :
    ∃ E, isSubset E B ∧ baireCompact E B (hg.embed ho w) ∧ (∃ f, belongs f E) ∧
      (∀ f, belongs f E → ∀ m, belongs m (hg.embed ho w) →
        ∃ g, belongs g E ∧ samePrefix f g m ∧ g ≠ f) ∧
      (∀ f, belongs f E → ∀ i, belongs i (hg.embed ho w) →
        groundLabelBelow (hg.embed ho a) i f i) ∧
      (∀ Z, groundInsertionFamily w a Z → ∃ z, belongs z Z ∧ functionGraph z w w ∧
        groundUltraMono z ∧ ∃ f, belongs f E ∧ groundEventuallyLE (hg.embed ho z) f (hg.embed ho w)) ∧
      (∀ x, belongs x E → ∃ h, functionGraph h w w ∧
        ∀ i, belongs i (hg.embed ho w) → groundLabelBelow x i (hg.embed ho h) i) := by
  let hq := hg.project ho.preorder π
  let _ := hq.zfc H.order
  let _ := hg.zfc ho
  obtain ⟨C,hC,_⟩ := ground_functions (hq.embed H.order w) (hq.embed H.order w)
  obtain ⟨K,hsub,_,⟨f,hf⟩,hperf,hlow,hins,y,B',W,S,F,hy,hmap,hrange⟩ :=
    hq.insertion_compact H ha (C := C) hC
  obtain ⟨U,hU,_⟩ := ground_sequences w H.1.1
  obtain ⟨T,hT,hTU,hK,hfin⟩ :=
    hmap.binaryMap.tree hrange (hq.embed_sequences H.order H.1.1 hU)
  obtain ⟨V,E,htr,hE,hc,hmem⟩ :=
    π.lift_compact_tree ho H.order hg H.1.1 hC hTU hK hfin hB
  obtain ⟨g,hfg,_⟩ := π.lift_real ho H.order hg ((hC f).mp (hsub f hf))
  refine ⟨E,fun _ hx => ((hE _).mp hx).1,hc,⟨g,(hmem f g hfg).mp hf⟩,?_,?_,?_,
    fun _ hx => π.bounded_branch_of_factor_laver ho H.order hg hl H.1.1 hC hB hK hT htr hE hfin
      (hq.labelListBound_proved H a C y B' W S F K hy hmap hrange) hx⟩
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


