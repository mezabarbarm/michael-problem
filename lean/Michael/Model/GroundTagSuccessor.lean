module

public import Michael.Forcing.GroundHistorySuccessor

/-! # The successor factor with a prescribed reader

This is the proof of `groundRegularStage.two_step`, keeping the comparison
between the evaluation function and the specific reader in the certificate. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R S L π T C κ K w i j Q Z m t Y e s d a c x y : M}

theorem groundRegularReader.two_step_record {B U J v D : M}
    (hz : groundRegularOrder P R Q Z m) (hJ : groundChildren J Q)
    (hB : groundRegularCarrier P R B) (hU : groundRegularMembers P R Q J B U)
    (hD : groundRegularReader U K e v Y D) (htab : groundRegularTable P R Q Z D Y t)
    (hw : omegaSet w) (hi : transitiveSet i) (hj : isSuccessor i j)
    (hC : functionOn C κ) (hy : graphAt C i Y) (ht : functionOn T κ) (hT : graphAt T i t)
    (hP : groundHistories P i C w) (hR : groundHistoryOrder R P T i)
    (hS : groundHistories S j C w) (hL : groundHistoryOrder L S T j)
    (hr : preorderOn P R) (hl : preorderOn S L) (hπ : groundHistoryProjection π S P i)
    (hp : GroundProjection π S L P R) :
    ∃ A, groundTwoStep P R S L Q Z m π A ∧
      ∀ s u, graphAt A s u → ∃ x, graphAt s i x ∧ groundRegularDecodes P R Q D x u := by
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
  refine ⟨A,⟨hp,hl,hz,ha,?_,?_,?_,?_⟩,dec⟩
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

