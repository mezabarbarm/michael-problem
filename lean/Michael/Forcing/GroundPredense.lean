module

public import Michael.Forcing.GroundMaximum
public import Michael.Forcing.GroundPreservation
public import Michael.Forcing.GroundIndexSystem

/-!
# Small predense subfamilies in the ground

For D and an internal well-order of D, retain indices which can be
selected by a condition incompatible with every earlier index.
The retained indices need not be an antichain. One selecting condition
per retained index gives an antichain and hence the required size bound.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R K D U A w B κ I C : M}

def groundPredense (R D U : M) : Prop :=
  isSubset U D ∧ ∀ p, belongs p D → ∃ i, belongs i U ∧ groundCompatible R p i

def groundPredenseF (R D U : Fin n) : Code n :=
  isSubsetF U D ⊓ allQ (impQ (belongsF (Fin.last n) D.castSucc)
    (exQ (belongsF (Fin.last (n+1)) U.castSucc.castSucc ⊓
      groundCompatibleF R.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundPredense (R D U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundPredenseF R D U).Realize a v ↔ groundPredense (v R) (v D) (v U) := by
  simp only [groundPredenseF,groundPredense,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_isSubset,
    realize_groundCompatible,Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundChainBound.predense (h : groundChainBound P R K)
    (ho : preorderOn P R) (hd : isSubset D P) :
    ∃ U, groundPredense R D U ∧ embeds U K := by
  obtain ⟨L,hl⟩ := ground_wellOrder D
  obtain ⟨U,hU⟩ := ground_separate D (exQ (groundSelectsF 0 1 2 4 3)) ![R,D,L]
  have hu (i : M) : belongs i U ↔ belongs i D ∧ ∃ p, groundSelects R D L p i := by
    simp only [hU,exQ,BoundedFormula.realize_ex,realize_groundSelects]
    rfl
  refine ⟨U,⟨fun i hi => ((hu i).mp hi).1,?_⟩,?_⟩
  · intro p hp
    have hpp := ho.1 p (hd _ hp)
    obtain ⟨r,hrp,i,hi⟩ := groundSelects.refine ho hl ⟨p,hp,p,hpp,hpp⟩
    exact ⟨i,(hu _).mpr ⟨hi.1,r,hi⟩,r,hrp,hi.2.1⟩
  · obtain ⟨F,hF,he⟩ := ground_uniformize U (groundSelectsF 0 1 2 4 3) ![R,D,L] (by
      intro i hi
      simp only [realize_groundSelects]
      exact ((hu i).mp hi).2)
    simp only [realize_groundSelects] at he
    obtain ⟨A,hA,_⟩ := hF.range
    have hf := hF.onto hA
    have sub : isSubset A P := by
      intro p hp
      obtain ⟨i,_,e⟩ := hf.2 p hp
      exact (ho.2.1 _ _ (he i p e).2.1).1
    have agree {i j p q : M} (e : graphAt F i p) (e' : graphAt F j q)
        (hc : groundCompatible R p q) : i = j :=
      groundSelects.agree (he i p e) (he j q e') ho hl hc
    have anti : groundAntichain P R A := by
      refine ⟨sub,fun p hp q hq e => ?_⟩
      obtain ⟨i,hi,hp⟩ := hf.2 _ hp
      obtain ⟨j,_,hq⟩ := hf.2 _ hq
      obtain rfl := agree hp hq e
      exact hf.1.single hi hp hq
    have inj : embeds U A := by
      refine ⟨F,hf.1,?_⟩
      rintro i j p ⟨hi,hj⟩
      have hpp := ho.1 p (sub _ ((hA p).mpr ⟨i,hi⟩))
      exact agree hi hj ⟨p,hpp,hpp⟩
    exact inj.trans (h _ anti)

/-- A common small bound for predense witnesses for every member of a
small indexed collection of subsets of P. -/
theorem groundChainBound.family (h : groundChainBound P R K)
    (ho : preorderOn P R) (hs : groundIndexSize K) (ha : embeds A K)
    (hd : ∀ D, belongs D A → isSubset D P) :
    ∃ B, isSubset B P ∧ embeds B K ∧
      ∀ D, belongs D A → ∃ U, groundPredense R D U ∧ isSubset U B := by
  obtain ⟨F,hF,he⟩ := ground_uniformize A
    (groundPredenseF 0 2 3 ⊓ embedsF 3 1) ![R,K] (by
      intro D hD
      simp only [BoundedFormula.realize_inf,realize_groundPredense,realize_embeds]
      exact h.predense ho (hd D hD))
  simp only [BoundedFormula.realize_inf,realize_groundPredense,realize_embeds] at he
  have he' : ∀ D U, graphAt F D U → groundPredense R D U ∧ embeds U K := he
  obtain ⟨Y,hy,_⟩ := hF.range
  have hf := hF.onto hy
  obtain ⟨B,hB⟩ := ground_union Y
  refine ⟨B,?_,?_,?_⟩
  · intro p hp
    obtain ⟨U,hu,hp⟩ := (hB _).mp hp
    obtain ⟨D,hD,hdu⟩ := hf.2 _ hu
    exact hd D hD p ((he' _ _ hdu).1.1 _ hp)
  · refine hs.union ha hF (fun _ _ _ e => (he' _ _ e).2) ?_
    intro p hp
    obtain ⟨U,hu,hp⟩ := (hB _).mp hp
    obtain ⟨D,hD,hdu⟩ := hf.2 _ hu
    exact ⟨D,hD,U,hdu,hp⟩
  · intro D hD
    obtain ⟨U,hu,hdu,_⟩ := hf.1.2 _ hD
    exact ⟨U,(he' _ _ hdu).1,fun p hp => (hB _).mpr ⟨U,hu,hp⟩⟩

theorem groundIndexSystem.bound_predense (h : groundIndexSystem w B K κ I C)
    (hh : groundHistories P κ C w) (ho : preorderOn P R) (hc : groundChainBound P R K)
    (ha : embeds A K) (hd : ∀ D, belongs D A → isSubset D P) :
    ∃ i, belongs i κ ∧ ∀ D, belongs D A → ∃ U, groundPredense R D U ∧
      ∀ p, belongs p U → ∀ j, groundActive p j → belongs j i := by
  obtain ⟨V,hv,hvk,hv'⟩ := hc.family ho h.size ha hd
  obtain ⟨i,hi,hb⟩ := h.bound_supports hvk (fun p hp => (hh p).mp (hv _ hp))
  refine ⟨i,hi,fun D hD => ?_⟩
  obtain ⟨U,hu,hs⟩ := hv' D hD
  exact ⟨U,hu,fun p hp => hb p (hs _ hp)⟩

end Michael.Internal
