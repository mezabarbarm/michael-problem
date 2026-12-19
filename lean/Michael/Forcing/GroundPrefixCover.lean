module

public import Michael.Forcing.GroundClosure
public import Michael.Forcing.GroundLocalization

/-!
# A prefix criterion for the internal chain condition

Assume that below each proper cut, every antichain has a small family
of representatives for prefix compatibility. Close a point of uncountable
cofinality under the support bounds of these representatives. Every
condition in the antichain agrees with a representative up to a cut
containing their common support, so they must coincide. A final use
of the cover at the closed point gives the cardinal bound.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R T C w B K κ I D U i b p q r : M}

def groundPrefixCover (P T D i U : M) : Prop :=
  isSubset U D ∧ ∀ p, belongs p D → ∃ q, belongs q U ∧
    ∃ r, belongs r P ∧ groundHistoryLE T i r p ∧ groundHistoryLE T i r q

def groundPrefixCoverF (P T D i U : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let p := (Fin.last n).castSucc.castSucc
  let q := (Fin.last (n+1)).castSucc
  let r := Fin.last (n+2)
  isSubsetF U D ⊓ allQ (impQ (belongsF (Fin.last n) D.castSucc)
    (exQ (belongsF (Fin.last (n+1)) U.castSucc.castSucc ⊓
      exQ (belongsF r (l P) ⊓ (groundHistoryLEF (l T) (l i) r p ⊓
        groundHistoryLEF (l T) (l i) r q)))))

theorem realize_groundPrefixCover (P T D i U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundPrefixCoverF P T D i U).Realize a v ↔
      groundPrefixCover (v P) (v T) (v D) (v i) (v U) := by
  simp only [groundPrefixCoverF,groundPrefixCover,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_isSubset,realize_groundHistoryLE,
    Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

/-- When the common support lies below the cut, a common refinement
on that cut can be followed by both tails. -/
theorem groundRules.compatible_of_cut (ht : groundRules T κ C w) (hw : omegaSet w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ)
    (hi : transitiveSet i) (hp : belongs p P) (hq : belongs q P) (hr' : belongs r P)
    (hd : ∀ j, groundActive p j → groundActive q j → belongs j i)
    (hle : groundHistoryLE T i r p) (hle' : groundHistoryLE T i r q) :
    groundCompatible R p q := by
  have hp' := (hh p).mp hp
  have hq' := (hh q).mp hq
  obtain ⟨S,hS,_⟩ := hq'.2
  obtain ⟨u,⟨hu,hu'⟩,_⟩ := hp'.splice hq' hw S
  obtain ⟨v,⟨hv,hv'⟩,_⟩ := hu'.splice ((hh r).mp hr') hw i
  have hvP := (hh v).mpr hv'
  have aux (d : M) (hle : groundHistoryLE T i r d)
      (hout : ∀ j, belongs j κ → ¬belongs j i → ∀ y, graphAt d j y →
          graphAt u j y ∨ isEmptySet y) : groundHistoryLE T κ v d := by
    intro j hj a x y ha hx hy
    by_cases hji : belongs j i
    · exact hle j hji a x y (hv.restrict_inside ha (fun _ hk =>
        hv.1.domain ((ha.1.entry hk).choose_spec.1.mono ha.2)) (hi _ hji))
        ((hv.inside hj hji x).mp hx) hy
    rcases hout j hj hji y hy with hy' | he
    · exact ht.refl (fun _ h => h) hv' j hj a x y ha hx ((hv.outside hj hji y).mpr hy')
    · obtain ⟨Y,hY,hxY⟩ := hv'.1.2 j x hx
      obtain ⟨t,ht',_⟩ := ht.1.entry hj
      exact ⟨t,ht',(ht.2 j t ht' a (ha.history hv') Y hY x hxY).2.1 y he⟩
  refine ⟨v,(hr.at_iff _ _).mpr ⟨hvP,hp,aux p hle ?_⟩,
    (hr.at_iff _ _).mpr ⟨hvP,hq,aux q hle' ?_⟩⟩
  · intro j hj hji y hy
    by_cases hs : belongs j S
    · right
      by_contra hn
      exact hji (hd j ⟨y,hy,hn⟩ ((hS j).mp hs).2)
    exact .inl ((hu.outside hj hs y).mpr hy)
  · intro j hj _ y hy
    by_cases he : isEmptySet y
    · exact .inr he
    exact .inl ((hu.inside hj ((hS j).mpr ⟨hj,y,hy,he⟩) y).mpr hy)

/-- Closing under the support bounds avoids a stationary-set argument. -/
theorem groundIndexSystem.chain_of_covers (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ)
    (hc : ∀ D, groundAntichain P R D → ∀ i, belongs i κ →
      ∃ U, groundPrefixCover P T D i U ∧ embeds U K) :
    groundChainBound P R K := by
  intro D hd
  let φ : Code 6 := belongsF 5 0 ⊓ exQ (groundPrefixCoverF 1 2 3 4 6 ⊓
    allQ (impQ (belongsF 7 6) (allQ (impQ (groundActiveF 7 8) (belongsF 8 5)))))
  have eq (i b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![κ,P,T,D] i) b) ↔
      belongs b κ ∧ ∃ U, groundPrefixCover P T D i U ∧
        ∀ q, belongs q U → ∀ j, groundActive q j → belongs j b := by
    simp only [φ,exQ,allQ,impQ,BoundedFormula.realize_ex,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,
      realize_groundPrefixCover,realize_groundActive,realize_belongs]
    rfl
  obtain ⟨F,hF,hb⟩ := ground_uniformize κ φ ![κ,P,T,D] (by
    intro i hi
    obtain ⟨U,hU,hu⟩ := hc D hd i hi
    obtain ⟨b,hb,hb'⟩ := h.bound_supports hu (fun q hq => (hh q).mp (hd.1 _ (hU.1 _ hq)))
    exact ⟨b,(eq i b).mpr ⟨hb,U,hU,hb'⟩⟩)
  simp only [eq] at hb
  obtain ⟨δ,hδ,hcof,hcl⟩ := h.second.closed_point h.size h.first h.omega
    (hF.bounded_by (fun i b h => (hb i b h).1))
  have htδ := h.second.cardinal.1.2 _ hδ
  have supp (p : M) (hp : belongs p D) : ∀ j, groundActive p j → belongs j δ := by
    obtain ⟨S,hS,hs⟩ := ((hh p).mp (hd.1 _ hp)).2
    obtain ⟨A,hA⟩ := ground_separate S (belongsF 1 0) ![δ]
    have ha (j : M) : belongs j A ↔ belongs j S ∧ belongs j δ := by
      simp only [hA,realize_belongs]
      rfl
    obtain ⟨i,hi,hbound⟩ := hcof A (fun j hj => ((ha j).mp hj).2)
      (hs.of_subset (fun j hj => ((ha j).mp hj).1))
    have hiκ := h.second.cardinal.1.1 _ hδ _ hi
    obtain ⟨b,hib,_⟩ := hF.entry hiκ
    obtain ⟨U,hU,hbound'⟩ := (hb i b hib).2
    obtain ⟨q,hq,r,hr',hle,hle'⟩ := hU.2 p hp
    have sub (j : M) (hj : groundActive q j) : belongs j δ :=
      htδ _ (hcl i b hi hib) _ (hbound' q hq j hj)
    have he : p = q := by
      apply hd.2 p hp q (hU.1 q hq)
      refine ht.compatible_of_cut h.omega hh hr (h.second.cardinal.1.2 _ hiκ)
        (hd.1 _ hp) (hd.1 _ (hU.1 _ hq)) hr' ?_ hle hle'
      intro j hj hj'
      exact hbound _ ((ha j).mpr ⟨(hS j).mpr ⟨h.second.cardinal.1.1 _ hδ _ (sub j hj'),hj⟩,sub j hj'⟩)
    exact he.symm ▸ sub
  obtain ⟨U,hU,hu⟩ := hc D hd δ hδ
  apply hu.of_subset
  intro p hp
  obtain ⟨q,hq,r,hr',hle,hle'⟩ := hU.2 p hp
  have he := hd.2 p hp q (hU.1 q hq) (ht.compatible_of_cut h.omega hh hr htδ
    (hd.1 _ hp) (hd.1 _ (hU.1 _ hq)) hr' (fun j hj _ => supp p hp j hj) hle hle')
  exact he.symm ▸ hq

end Michael.Internal
