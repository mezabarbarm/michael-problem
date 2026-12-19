module

public import Michael.Forcing.GroundMasterAdvance
public import Michael.Forcing.GroundRegularLocal

/-! # Realizing a successor of the history order as a two-step order -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R S L π T C κ K w i j Q Z m t Y e s d a c x y : M}

theorem groundHistoryLE.successor_iff (hi : transitiveSet i) (hj : isSuccessor i j)
    (ht : functionOn T κ) (hT : graphAt T i t)
    (hs : groundHistory s j C w) (hd : groundHistory d j C w)
    (ha : groundRestriction a s i) (hc : groundRestriction c d i)
    (hx : graphAt s i x) (hy : graphAt d i y) :
    groundHistoryLE T j s d ↔ groundHistoryLE T i a c ∧ atomLookup t a x y := by
  constructor
  · intro h
    exact ⟨h.restrict (fun _ h => (hj _).mpr (.inl h)) ha hc,
      (groundComparison.at_iff ht hT).mp (h i ((hj i).mpr (.inr rfl)) a x y ha hx hy)⟩
  · rintro ⟨h,hxy⟩ k hk u z v hu hz hv
    rcases (hj k).mp hk with hki|rfl
    · obtain ⟨r,hr,_⟩ := ha.1.restrict (hi k hki)
      obtain rfl := hu.unique hs.1.1 (hr.trans ha)
      exact h _ hki _ _ _ hr ((ha.at_iff hs.1.1 hki z).mpr hz)
        ((hc.at_iff hd.1.1 hki v).mpr hv)
    · obtain rfl := hu.unique hs.1.1 ha
      obtain rfl := hs.1.1.single hx hz
      obtain rfl := hd.1.1.single hy hv
      exact ⟨t,hT,hxy⟩

theorem groundRegularStage.two_step (h : groundRegularStage P R Q Z m K Y e t)
    (hw : omegaSet w) (hi : transitiveSet i) (hj : isSuccessor i j)
    (hC : functionOn C κ) (hy : graphAt C i Y) (ht : functionOn T κ) (hT : graphAt T i t)
    (hP : groundHistories P i C w) (hR : groundHistoryOrder R P T i)
    (hS : groundHistories S j C w) (hL : groundHistoryOrder L S T j)
    (hr : preorderOn P R) (hl : preorderOn S L) (hπ : groundHistoryProjection π S P i)
    (hp : GroundProjection π S L P R) :
    ∃ A, groundTwoStep P R S L Q Z m π A := by
  obtain ⟨hz,J,B,U,b,D,hJ,_,hB,hU,_,_,hD,htab⟩ := h
  have hij := (hj i).mpr (.inr rfl)
  obtain ⟨A,ha,he⟩ := ground_uniformize S
    (exQ (graphAtF 5 4 7 ⊓ groundRegularDecodesF 0 1 2 3 7 6)) ![P,R,Q,D,i] (by
      intro s hs
      obtain ⟨x,hx,_⟩ := ((hS s).mp hs).1.1.entry hij
      obtain ⟨u,hu⟩ := hD.decodes hU (((hS s).mp hs).1.letter hC hy hx)
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_groundRegularDecodes]
      exact ⟨u,x,hx,hu⟩)
  have dec (s u : M) (e : graphAt A s u) :
      ∃ x, graphAt s i x ∧ groundRegularDecodes P R Q D x u := by
    have h := he s u e
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
      realize_groundRegularDecodes] at h
    exact h
  refine ⟨A,hp,hl,hz,ha,?_,?_,?_,?_⟩
  · intro s y hy
    obtain ⟨_,_,h⟩ := dec s y hy
    exact h.name
  · intro s y hy p hp
    obtain ⟨_,_,h⟩ := dec s y hy
    exact h.mem hp
  · intro s d a c z v hsa hdc hsz hdv
    have hs := ha.domain hsz
    have hd := ha.domain hdv
    have haP := hπ.1.value hs hsa
    have hcP := hπ.1.value hd hdc
    obtain ⟨x,hx,hxz⟩ := dec _ _ hsz
    obtain ⟨y,hdy,hyv⟩ := dec _ _ hdv
    have hs' := (hS s).mp hs
    have hd' := (hS d).mp hd
    rw [hL.at_iff,hR.at_iff,
      groundHistoryLE.successor_iff hi hj ht hT hs' hd' (hπ.2 _ _ hsa) (hπ.2 _ _ hdc) hx hdy,
      htab.compare_iff hr hz.2.1 hJ hU hD haP (hs'.1.letter hC hy hx) (hd'.1.letter hC hy hdy)
        hxz hyv]
    simp only [hs,hd,haP,hcP,true_and]
  · intro p z hmem
    obtain ⟨x,hx,u,hxu,hez⟩ := hD.local_letter hr hz hJ hB hU hmem
    obtain ⟨s,⟨hs,hps,hsx⟩,_⟩ := ((hP p).mp hmem.1).append hw hj hy hx
    have hsS := (hS s).mpr hs
    obtain ⟨v,hv,_⟩ := ha.entry hsS
    obtain ⟨x',hx',hxv⟩ := dec _ _ hv
    obtain rfl := hs.1.1.single hsx hx'
    exact ⟨s,v,(hπ.at_iff hS hsS p).mpr hps,hv,(hxv.eq hxu hr hJ hU hD hmem.1).trans hez hr⟩

end Michael.Internal
