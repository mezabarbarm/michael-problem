module

public import Michael.Ultra.GroundUltraEdgeDecide
public import Michael.Ultra.GroundUltraGenericSelected
public import Michael.Ultra.GroundColorBatch

/-! # From choices on children to one finite selector at every parent

An edge has at most one endpoint at a given parent and label.  The
uniform width at the parent is the successor of its internal length.
No bound on the number of children is needed.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 900000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω U w L Q T J r s P R T0 B W i Y : M} {G : Set M}

theorem groundPureRow.meet (h : groundPureRow R T0 B W i Q Y)
    (hg : GroundGeneric P R G) (ho : preorderOn P R) (hQ : Q ∈ G) :
    ∃ q ∈ G, groundDecision R T0 B W i q Y := by
  obtain ⟨D,hD⟩ := ground_separate P (groundDecisionF 0 1 2 3 4 6 5) ![R,T0,B,W,i,Y]
  have hd (p : M) : belongs p D ↔ belongs p P ∧ groundDecision R T0 B W i p Y := by
    rw [hD p,realize_groundDecision]
    rfl
  obtain ⟨q,hq,hqd⟩ := hg.local_meet ho hQ D (by
    intro p _ hp
    obtain ⟨q,hqp,hq⟩ := h p hp
    exact ⟨q,hqp,(hd q).mpr ⟨(ho.2.1 _ _ hqp).1,hq⟩⟩)
  exact ⟨q,hq,((hd q).mp hqd).2⟩

private theorem map_pick_one (hJ : functionOn J T) (Ω Q s : M) :
    ∃ B, ∀ e y, graphAt B e y ↔ ∃ v Y, belongs v Q ∧ groundUltraNext Ω s e v ∧
      graphAt J v Y ∧ belongs y Y := by
  obtain ⟨D,hD⟩ := hJ.union_range
  obtain ⟨C,hC⟩ := ground_pair_bound Ω D
  obtain ⟨B,hB⟩ := ground_separate C (exQ <| exQ <| exQ <| exQ <| pairCodeF 4 5 6 ⊓
      (belongsF 7 0 ⊓ (groundUltraNextF 1 2 5 7 ⊓ (graphAtF 3 7 8 ⊓ belongsF 6 8))))
    ![Q,Ω,s,J]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_pairCode,
    realize_belongs,realize_groundUltraNext,realize_graphAt] at hB
  refine ⟨B,fun e y => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,hpe⟩
    obtain ⟨_,e',y',v,Y,hpe',hv,hn,hj,hy⟩ := (hB p).mp hp
    obtain ⟨rfl,rfl⟩ := hpe.inj hpe'
    exact ⟨v,Y,hv,hn,hj,hy⟩
  · rintro ⟨v,Y,hv,hn,hj,hy⟩
    obtain ⟨p,hp⟩ := pairCode_exists e y
    have he : belongs e Ω := by
      obtain ⟨i,j,_,_,hf,_,hve⟩ := hn
      exact hf.value ((show functionOn v j from ⟨_,hf⟩).domain hve) hve
    exact ⟨p,(hB p).mpr ⟨hC e he y ((hD y).mpr ⟨v,Y,hj,hy⟩) p hp,
      e,y,v,Y,hp,hv,hn,hj,hy⟩,hp⟩

theorem groundUltraTree.map_pick (hQ : groundUltraTree Ω w L U r Q)
    (hw : omegaSet w) (hJ : functionOn J T)
    (hwidth : ∀ v Y i j, belongs v Q → graphAt J v Y → belongs i w →
      isSuccessor i j → functionGraph v j Ω → embeds Y j) :
    ∃ S, functionOn S Q ∧ (∀ s B, graphAt S s B → groundFinitePick Ω w B) ∧
      ∀ s B e y, graphAt S s B → (graphAt B e y ↔
        ∃ v Y, belongs v Q ∧ groundUltraNext Ω s e v ∧ graphAt J v Y ∧ belongs y Y) := by
  let φ : Code 5 := allQ <| allQ <| iffQ (graphAtF 4 5 6) <| exQ <| exQ <|
    belongsF 7 0 ⊓ (groundUltraNextF 1 3 5 7 ⊓ (graphAtF 2 7 8 ⊓ belongsF 6 8))
  have hv (s B : M) : φ.Realize default (Fin.snoc (Fin.snoc ![Q,Ω,J] s) B) ↔
      ∀ e y, graphAt B e y ↔ ∃ v Y, belongs v Q ∧ groundUltraNext Ω s e v ∧
        graphAt J v Y ∧ belongs y Y := by
    simp only [φ,allQ,exQ,iffQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_belongs,
      realize_groundUltraNext,realize_graphAt]
    rfl
  obtain ⟨S,hS,h⟩ := ground_uniformize Q φ ![Q,Ω,J] (by
    intro s _
    obtain ⟨B,hB⟩ := map_pick_one hJ Ω Q s
    exact ⟨B,(hv s B).mpr hB⟩)
  simp only [hv] at h
  refine ⟨S,hS,?_,fun s B e y hg => h s B hg e y⟩
  intro s B hs
  obtain ⟨i,hi,hsi⟩ := (hQ.2 s (hS.domain hs)).2.1.1
  obtain ⟨j,hj,hij⟩ := hw.1.2 i hi
  refine ⟨j,hj,fun e _ => ?_⟩
  by_cases hex : ∃ v Y, belongs v Q ∧ groundUltraNext Ω s e v ∧ graphAt J v Y
  · obtain ⟨v,Y,hvQ,hn,hjv⟩ := hex
    refine ⟨Y,fun y => ⟨fun hy => (h s B hs e y).mpr ⟨v,Y,hvQ,hn,hjv,hy⟩,?_⟩,?_⟩
    · intro hy
      obtain ⟨v',Y',_,hn',hjv',hy'⟩ := (h s B hs e y).mp hy
      obtain rfl := hn.unique hn'
      obtain rfl := hJ.single hjv hjv'
      exact hy'
    · obtain ⟨i',j',hsi',hij',hvj,_,_⟩ := hn
      obtain rfl := hsi.domain_unique hsi'
      obtain rfl := hij.unique hij'
      exact hwidth v Y i j hvQ hjv hi hij hvj
  · obtain ⟨d,_,hd⟩ := hw.1.1
    refine ⟨d,fun y => ⟨fun hy => (hd y hy).elim,?_⟩,
      embeds.of_subset (fun y hy => (hd y hy).elim) (embeds.refl j)⟩
    intro hy
    obtain ⟨v,Y,hvQ,hn,hjv,_⟩ := (h s B hs e y).mp hy
    exact (hex ⟨v,Y,hvQ,hn,hjv⟩).elim

end Michael.Internal

