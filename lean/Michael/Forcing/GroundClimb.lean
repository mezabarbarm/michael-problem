module

public import Michael.Forcing.GroundMasterSystem

/-! # The interval assertion for internal proper iterations -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {T C w κ K U i j k P R S L Q Z π σ τ p q W : M}

def groundClimb (T C w U i j : M) : Prop :=
  ∀ P R, groundLayer T C w i P R → ∀ S L, groundLayer T C w j S L →
    ∀ π, groundHistoryProjection π S P i →
    ∀ p, belongs p P → groundSupported p U → groundMasterOn P R U p →
    ∀ W, belongs W U → isSubset W S → groundProjectedPredense R π W p →
    ∃ s, belongs s S ∧ groundRestriction p s i ∧ groundSupported s U ∧
      groundMasterOn S L U s ∧ groundHitBelow L W s

def groundClimbF (T C w U i j : Fin n) : Code n := groundReindex
  (allQ (allQ (impQ (groundLayerF 0 1 2 4 6 7)
    (allQ (allQ (impQ (groundLayerF 0 1 2 5 8 9)
      (allQ (impQ (groundHistoryProjectionF 10 8 6 4)
        (allQ (impQ (belongsF 11 6) (impQ (groundSupportedF 11 3) (impQ (groundMasterOnF 6 7 3 11)
          (allQ (impQ (belongsF 12 3) (impQ (isSubsetF 12 8)
            (impQ (groundProjectedPredenseF 7 10 12 11)
              (exQ (belongsF 13 8 ⊓ (groundRestrictionF 11 13 4 ⊓ (groundSupportedF 13 3 ⊓
                (groundMasterOnF 8 9 3 13 ⊓ groundHitBelowF 9 12 13)))))))))))))))))))))
  ![T,C,w,U,i,j]

theorem realize_groundClimb (T C w U i j : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundClimbF T C w U i j).Realize e v ↔
      groundClimb (v T) (v C) (v w) (v U) (v i) (v j) := by
  simp only [groundClimbF,realize_groundReindex,groundClimb,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundLayer,realize_groundHistoryProjection,
    realize_belongs,realize_groundSupported,realize_groundMasterOn,realize_isSubset,
    realize_groundProjectedPredense,realize_groundRestriction,realize_groundHitBelow]
  rfl

def groundClimbTo (T C w U j : M) : Prop :=
  ∀ i, ordinalSet i → isSubset i j → belongs i U → groundClimb T C w U i j

def groundClimbToF (T C w U j : Fin n) : Code n := groundReindex
  (allQ (impQ (ordinalSetF 5) (impQ (isSubsetF 5 4)
    (impQ (belongsF 5 3) (groundClimbF 0 1 2 3 5 4))))) ![T,C,w,U,j]

theorem realize_groundClimbTo (T C w U j : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundClimbToF T C w U j).Realize e v ↔
      groundClimbTo (v T) (v C) (v w) (v U) (v j) := by
  simp only [groundClimbToF,realize_groundReindex,groundClimbTo,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_ordinalSet,
    realize_isSubset,realize_belongs,realize_groundClimb]
  rfl

variable [M ⊨ ZFC.theory]

theorem ground_climb_refl (T C w U i : M) : groundClimb T C w U i i := by
  intro P R hP S L hS π hπ p hp hs hm W _ hW hd
  obtain ⟨rfl,rfl⟩ := hP.unique hS
  refine ⟨p,hp,⟨((hP.1 p).mp hp).1.1,fun _ e => e⟩,hs,hm,?_⟩
  intro a ha
  obtain ⟨x,hx,c,hc,hac⟩ := hd _ ha
  have hf := ((hP.1 _).mp (hW _ hx)).1.1
  obtain rfl := (hπ.2 _ _ hc).unique hf ⟨hf,fun _ e => e⟩
  exact ⟨_,hx,hac⟩

theorem groundHistoryProjection.compose_at {s : M} (hπ : groundHistoryProjection π S P i)
    (hs : groundHistories S j C w) (hsq : groundHistoryProjection σ S Q k)
    (hqp : groundHistoryProjection τ Q P i) (hs' : graphAt σ s q) (hq : graphAt τ q p) :
    graphAt π s p :=
  (hπ.at_iff hs ((show functionOn σ S from ⟨Q,hsq.1⟩).domain hs') p).mpr
    ((hqp.2 _ _ hq).trans (hsq.2 _ _ hs'))

namespace groundMasterSystem
variable (h : groundMasterSystem T C w κ K U)
include h

theorem layer (hi : ordinalSet i) (hiκ : isSubset i κ) :
    ∃ P R, groundLayer T C w i P R := by
  obtain ⟨P,R,_,hP,hR,_⟩ := h.rules.order h.alphabet hiκ hi.1
  exact ⟨P,R,hP,hR⟩

theorem order (hi : ordinalSet i) (hiκ : isSubset i κ) (hP : groundLayer T C w i P R) :
    preorderOn P R := by
  obtain ⟨P',R',_,hP',hR',_,ho⟩ := h.rules.order h.alphabet hiκ hi.1
  obtain ⟨rfl,rfl⟩ := hP.unique ⟨hP',hR'⟩
  exact ho.preorder

theorem restrict (hi : ordinalSet i) (hjκ : isSubset j κ) (hij : isSubset i j)
    (hP : groundLayer T C w i P R) (hS : groundLayer T C w j S L)
    (hπ : groundHistoryProjection π S P i) : GroundProjection π S L P R :=
  hπ.projection h.omega h.alphabet h.rules hjκ hij hi.1 hS.1 hP.1 hS.2 hP.2

/-- Move the target through an intermediate projection, keeping the
already constructed history unchanged. -/
theorem climb_via (hk : ordinalSet k) (hj : ordinalSet j)
    (hjκ : isSubset j κ) (hik : isSubset i k) (hkj : isSubset k j)
    (hku : belongs k U) (hju : belongs j U) (ih : groundClimb T C w U i k)
    (hP : groundLayer T C w i P R) (hQ : groundLayer T C w k Q Z) (hS : groundLayer T C w j S L)
    (hπ : groundHistoryProjection π S P i) (hσ : groundHistoryProjection σ S Q k)
    (hp : belongs p P) (hs : groundSupported p U) (hm : groundMasterOn P R U p)
    (hwu : belongs W U) (hw : isSubset W S) (hd : groundProjectedPredense R π W p) :
    ∃ q, belongs q Q ∧ groundRestriction p q i ∧ groundSupported q U ∧
      groundMasterOn Q Z U q ∧ groundProjectedPredense Z σ W q := by
  obtain ⟨τ,hτ,_⟩ := ground_history_projection hQ.1 hP.1 hik
  obtain ⟨Y,hyu,hy⟩ := (h.closed k j hk hj hjκ hku hju hkj Q Z hQ S L hS σ hσ W hwu hw).1
  have he : groundProjectedPredense R τ Y p := by
    intro a ha
    obtain ⟨x,hx,c,hxc,hac⟩ := hd a ha
    obtain ⟨y,hyq,hxy,_⟩ := hσ.1.2 x (hw _ hx)
    obtain ⟨d,_,hyd,_⟩ := hτ.1.2 y hyq
    obtain rfl := hπ.1.single (hw _ hx) hxc (hπ.compose_at hS.1 hσ hτ hxy hyd)
    exact ⟨y,(hy y).mpr ⟨x,hx,hxy⟩,_,hyd,hac⟩
  obtain ⟨q,hq,hr,hs',hm',ht⟩ :=
    ih P R hP Q Z hQ τ hτ p hp hs hm Y hyu (hy.subset hσ.1 hw) he
  refine ⟨q,hq,hr,hs',hm',?_⟩
  intro a ha
  obtain ⟨y,hy',hay⟩ := ht a ha
  obtain ⟨x,hx,hxy⟩ := (hy y).mp hy'
  exact ⟨x,hx,y,hxy,hay⟩

theorem climb_succ (hj : ordinalSet j) (hjκ : isSubset j κ)
    (hik : isSubset i k) (hkj : isSuccessor k j)
    (hju : belongs j U) (ih : groundClimb T C w U i k) : groundClimb T C w U i j := by
  intro P R hP S L hS π hπ p hp hs hm W hwu hw hd
  have hk' := (hkj k).mpr (.inr rfl)
  have hk := hj.member hk'
  have hkκ := hjκ k hk'
  have hku := (h.cuts k j hkκ hkj).mpr hju
  obtain ⟨Q,Z,hQ⟩ := h.layer hk (h.ordinal.1 k hkκ)
  have hkj' : isSubset k j := fun _ e => (hkj _).mpr (.inl e)
  obtain ⟨σ,hσ,_⟩ := ground_history_projection hS.1 hQ.1 hkj'
  obtain ⟨q,hq,hr,hs',hm',hd'⟩ := h.climb_via hk hj hjκ hik hkj' hku hju ih
    hP hQ hS hπ hσ hp hs hm hwu hw hd
  obtain ⟨s,hσs,hm'',ht⟩ := h.step k hkκ hku j hkj Q Z hQ S L hS σ hσ q hq hm' W hwu hw hd'
  have hss := (show functionOn σ S from ⟨Q,hσ.1⟩).domain hσs
  have hqs := hσ.2 _ _ hσs
  have hf := ((hS.1 s).mp hss).1.1
  refine ⟨s,hss,hr.trans hqs,?_,hm'',ht⟩
  rintro d ⟨x,hx,hn⟩
  rcases (hkj _).mp (hf.domain hx) with e|rfl
  · exact hs' d ⟨x,(hqs.at_iff hf e x).mpr hx,hn⟩
  · exact hku

end groundMasterSystem
end Michael.Internal
