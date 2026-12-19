module

public import Michael.First.GroundInsertionRealize
public import Michael.Forcing.GroundCluster

/-! # One coherent branch for all insertion fronts

The binary words provided by the density argument need not be
compatible with each other. We extend them by zeroes, then take
an internal cluster point of these total binary sequences.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w A B d a z y N e o k u : M}

theorem ground_binary_alphabet (hw : omegaSet w) (he : isEmptySet e)
    (ho : isSuccessor e o) (hB : doubleton B e o) : groundFinite B w := by
  obtain ⟨i,hi,hi0⟩ := hw.1.1
  obtain rfl := hi0.unique he
  obtain ⟨j,hj,hj0⟩ := hw.1.2 i hi
  obtain rfl := hj0.unique ho
  obtain ⟨k,hk,hk0⟩ := hw.1.2 j hj
  apply (groundFinite.omega_member hk).of_subset
  intro b hb
  rcases (hB b).mp hb with rfl | rfl
  · exact (hk0 _).mpr (.inl ((hj0 _).mpr (.inr rfl)))
  · exact (hk0 _).mpr (.inr rfl)

theorem ground_extend_word (hw : omegaSet w) (hb : belongs e B)
    (hk : belongs k w) (hu : functionGraph u k B) :
    ∃ r, functionGraph r w B ∧ isSubset u r := by
  let φ : Code 4 := graphAtF 0 2 3 ⊔ (notQ (exQ (graphAtF 0 2 4)) ⊓ sameF 3 1)
  obtain ⟨r,hr,hr'⟩ := ground_definable_function w B φ ![u,e]
    (fun i x => graphAt u i x ∨ (¬ (∃ y, graphAt u i y) ∧ x = e))
    (fun _ _ => by
      simp only [φ,exQ,notQ,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
        BoundedFormula.realize_ex,BoundedFormula.realize_not,realize_graphAt,realize_same]
      rfl)
    (fun i _ => by
      by_cases hi : ∃ z, graphAt u i z
      · obtain ⟨z,hz⟩ := hi
        refine ⟨z,.inl hz,?_⟩
        rintro y (hy | ⟨hn,_⟩)
        · exact (show functionOn u k from ⟨B,hu⟩).single hy hz
        · exact (hn ⟨z,hz⟩).elim
      · refine ⟨e,.inr ⟨hi,rfl⟩,?_⟩
        rintro y (hy | ⟨_,hy⟩)
        · exact (hi ⟨y,hy⟩).elim
        · exact hy)
    (fun i _ x hx => by
      rcases hx with hx | ⟨_,rfl⟩
      · exact hu.value ((show functionOn u k from ⟨B,hu⟩).domain hx) hx
      · exact hb)
  refine ⟨r,hr,fun p hp => ?_⟩
  obtain ⟨i,hi,b,_,hp'⟩ := hu.1 p hp
  exact (graphAt_iff hp' r).mp ((hr' i (hw.transitive k hk i hi) b).mpr (.inl ⟨p,hp,hp'⟩))

theorem ground_binary_cluster {Y : M} (hw : omegaSet w) (hB : groundFinite B w)
    (hY : functionOn Y w) (h : ∀ k b, graphAt Y k b → functionGraph b w B) :
    ∃ b, functionGraph b w B ∧ groundCluster w Y b := by
  apply ground_cluster hw hY h
  intro i hi
  refine ⟨B,hB,?_⟩
  rintro k a ⟨r,hr,ha⟩
  exact (h k r hr).value hi ha

theorem groundLabelInsert.path (h : groundLabelInsert w A d a z N y)
    (hw : omegaSet w) (he : isEmptySet e) (ho : isSuccessor e o)
    (hB : doubleton B e o) (hA : groundSequences A B w) :
    ∃ b, functionGraph b w B ∧ groundLabelFront d a z N b y := by
  let φ : Code 9 := functionGraphF 8 0 1 ⊓ exQ (functionOnF 9 7 ⊓
    (isSubsetF 9 8 ⊓ groundLabelFrontF 2 3 4 5 9 6))
  have eq (k b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,B,d,a,z,N,y] k) b) ↔
      functionGraph b w B ∧ ∃ u, functionOn u k ∧ isSubset u b ∧ groundLabelFront d a z N u y := by
    simp only [φ,exQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,realize_functionGraph,
      realize_functionOn,realize_isSubset,realize_groundLabelFront]
    rfl
  obtain ⟨Y,hY,hY'⟩ := ground_uniformize w φ ![w,B,d,a,z,N,y] (by
    intro k hk
    obtain ⟨u,hu,huk,hfront⟩ := h k hk
    obtain ⟨j,_,huB⟩ := (hA u).mp hu
    obtain ⟨C,hC⟩ := huk
    obtain rfl := hC.domain_unique huB
    obtain ⟨b,hb,hsub⟩ := ground_extend_word hw ((hB e).mpr (.inl rfl)) hk huB
    exact ⟨b,(eq k b).mpr ⟨hb,u,⟨B,huB⟩,hsub,hfront⟩⟩)
  simp only [eq] at hY'
  obtain ⟨b,hb,hc⟩ := ground_binary_cluster hw (ground_binary_alphabet hw he ho hB)
    hY (fun _ _ h => (hY' _ _ h).1)
  refine ⟨b,hb,?_⟩
  rintro i ⟨v,hv⟩ hN s ⟨j,hj,hs⟩
  have hi := (show functionOn b w from ⟨_,hb⟩).domain hv
  obtain ⟨l,hl,hl'⟩ := hw.1.2 i hi
  obtain rfl := hj.unique hl'
  obtain ⟨k,c,hkc,hjk,hbc⟩ := hc j hl
  obtain ⟨hcf,u,huk,huc,hfront⟩ := hY' _ _ hkc
  have hjk' := (hw.member_ordinal (hY.domain hkc)).1 j hjk
  obtain ⟨x,hx,_⟩ := huk.entry (hjk' i ((hj i).mpr (.inr rfl)))
  apply hfront i ⟨x,hx⟩ hN s
  have hsc : groundRestriction s c j := by
    refine ⟨hs.1,fun p hp => ?_⟩
    obtain ⟨_,hsf⟩ := hs.1
    obtain ⟨v,hv',t,_,hp'⟩ := hsf.1 p hp
    exact (graphAt_iff hp' c).mp ((hbc v hv' t).mp ⟨p,hs.2 p hp,hp'⟩)
  exact ⟨j,hj,hsc.nested ⟨huk,huc⟩ ⟨_,hcf⟩ hjk'⟩

end Michael.Internal
