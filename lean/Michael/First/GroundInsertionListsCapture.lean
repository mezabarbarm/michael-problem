module

public import Michael.First.GroundInsertionListsTransfer
public import Michael.Forcing.GroundRelativeLaverGeneric

/-! # Capture of the output prefixes of a new branch

The alphabets are the finite levels of the tree in the intermediate
extension, not the full sets of words in the original ground. To see
that an active decision in the large forcing really lies in the right
level, descend the assertion about the tree along the projection.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {P R t D J X w U L d a : M} {G H : Set M} {n : ℕ}

namespace GroundProjection

theorem descend_formula (π : GroundProjection L P R D J)
    (ho : forcingOrder P R t) (hs : forcingOrder D J X)
    (hd : graphAt L d a) (φ : Code n) (v : Fin n → GroundName D)
    (hall : ∀ (F : Set M) (hf : GroundGeneric P R F), d ∈ F →
      φ.Realize default ((hf.project ho.preorder π).interpret hs.preorder ∘ v))
    (hq : GroundGeneric D J H) (ha : a ∈ H) :
    φ.Realize default (hq.interpret hs.preorder ∘ v) := by
  by_contra hno
  obtain ⟨r,hr,hn⟩ := (hq.truth hs.preorder (notQ φ) v).mp (by
    simp only [notQ,BoundedFormula.realize_not]
    exact hno)
  obtain ⟨p,_,hpa,hpr⟩ := hq.directed ha hr
  obtain ⟨s,hsd,hsp⟩ := π.lift hd hpa
  obtain ⟨F,hsF,hf⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hsd).1
  let hq' := hf.project ho.preorder π
  have hn' := (hq'.truth hs.preorder (notQ φ) v).mpr
    ⟨r,hq'.upward (show p ∈ {a | ∃ u ∈ F, graphAt L u a} from ⟨s,hsF,hsp⟩) hpr,hn⟩
  simp only [notQ,BoundedFormula.realize_not] at hn'
  exact hn' (hall F hf (hf.upward hsF hsd))

theorem capture_branch (π : GroundProjection L P R D J)
    (ho : forcingOrder P R t) (hs : forcingOrder D J X) (hg : GroundGeneric P R G)
    (hl : groundRelativeLaver hs R L w)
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
  obtain ⟨Y,hY,hcap⟩ := hg.relative_laver_function ho hl π hsG hsf g hw (by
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

end GroundProjection
end Michael.Internal
