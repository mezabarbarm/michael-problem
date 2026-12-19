module

public import Michael.Forcing.GroundThreadClosed
public import Michael.Forcing.GroundRealRelations

/-! # Simultaneous closure for all intervals of an internal iteration -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R S L π W F E U p a x b y D Y w A V κ C T K i j : M}

def groundSupported (p U : M) : Prop := ∀ i, groundActive p i → belongs i U

def groundSupportedF (p U : Fin n) : Code n :=
  allQ (impQ (groundActiveF p.castSucc (Fin.last n)) (belongsF (Fin.last n) U.castSucc))

theorem realize_groundSupported (p U : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundSupportedF p U).Realize e v ↔ groundSupported (v p) (v U) := by
  simp only [groundSupportedF,groundSupported,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_groundActive,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

def groundIntervalClosed (T C w i j U : M) : Prop :=
  isSubset i j → ∀ P R, groundLayer T C w i P R →
    ∀ S L, groundLayer T C w j S L →
      ∀ π, groundHistoryProjection π S P i → groundThreadClosed P R S L π U

def groundIntervalClosedF (T C w i j U : Fin n) : Code n := groundReindex
  (impQ (isSubsetF 3 4) (allQ (allQ (impQ (groundLayerF 0 1 2 3 6 7)
    (allQ (allQ (impQ (groundLayerF 0 1 2 4 8 9)
      (allQ (impQ (groundHistoryProjectionF 10 8 6 3) (groundThreadClosedF 6 7 8 9 10 5))))))))))
  ![T,C,w,i,j,U]

theorem realize_groundIntervalClosed (T C w i j U : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundIntervalClosedF T C w i j U).Realize e v ↔
      groundIntervalClosed (v T) (v C) (v w) (v i) (v j) (v U) := by
  simp only [groundIntervalClosedF,realize_groundReindex,groundIntervalClosed,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_isSubset,realize_groundLayer,
    realize_groundHistoryProjection,realize_groundThreadClosed]
  rfl

structure groundMasterSystem (T C w κ K U : M) : Prop where
  omega : omegaSet w
  ordinal : ordinalSet κ
  alphabet : groundAlphabet κ K C
  rules : groundRules T κ C w
  small : embeds U w
  cuts : ∀ i j, belongs i κ → isSuccessor i j → (belongs i U ↔ belongs j U)
  stages : ∀ i, ordinalSet i → isSubset i κ → belongs i U →
    ∀ P, groundHistories P i C w → belongs P U
  supports : ∀ i, ordinalSet i → isSubset i κ →
    ∀ p, groundHistory p i C w → belongs p U → groundSupported p U
  separative : ∀ i, ordinalSet i → isSubset i κ →
    ∀ P R, groundLayer T C w i P R → separativeOn P R
  step : ∀ i, belongs i κ → belongs i U → groundLayerAdvance T C w i U
  closed : ∀ i j, ordinalSet i → ordinalSet j → isSubset j κ →
    belongs i U → belongs j U → groundIntervalClosed T C w i j U

variable [M ⊨ ZFC.theory]

namespace groundHistoryParameters
variable (h : groundHistoryParameters κ C w D V A)
include h

theorem bound (hk : ordinalSet κ) (hi : belongs i D) : isSubset i κ :=
  (((h.cuts.ordinal hk).member hi).subset_iff_le hk).mpr ((h.cuts i).mp hi)

theorem cut_iff (hk : ordinalSet κ) (hi : ordinalSet i) : belongs i D ↔ isSubset i κ :=
  (h.cuts i).trans (hi.subset_iff_le hk).symm

theorem supports (hw : omegaSet w) (hk : ordinalSet κ) :
    groundClosedSets w A (fun U => ∀ p, belongs p V → belongs p U → groundSupported p U) := by
  obtain ⟨B,G,hG,he⟩ := ground_function V (groundSupportF 2 1 0) ![κ] (by
    intro p _
    simp only [realize_groundSupport]
    exact ground_support p κ)
  simp only [realize_groundSupport] at he
  have hg : functionOn G V := ⟨B,hG.1⟩
  obtain ⟨F,hF,hf⟩ := groundOpSmall.unary (A := A) hw hg (by
    intro p X hX
    have hp := hg.domain hX
    have hs : groundSupport X p κ := (he p hp X).mp hX
    obtain ⟨i,_,hpi,Y,hY,hy⟩ := (h.stages p).mp hp
    refine ⟨embeds.of_subset ?_ hy,fun j hj => h.cut j ((h.cuts j).mpr
      (.inl (((hs j).mp hj).1)))⟩
    intro j hj
    obtain ⟨_,x,hx,hn⟩ := (hs j).mp hj
    exact (hY j).mpr ⟨hpi.1.domain hx,x,hx,hn⟩)
  refine ⟨F,hF,?_⟩
  rintro U hu _ hc p hp hpu j ⟨x,hx,hn⟩
  obtain ⟨i,hi,hpi⟩ := (h.stages p).mp hp
  obtain ⟨X,hX,_⟩ := hg.entry hp
  have hs : groundSupport X p κ := (he p hp X).mp hX
  exact hf U hu hc p hpu X hX j ((hs j).mpr ⟨h.bound hk hi j (hpi.1.1.domain hx),x,hx,hn⟩)

theorem intervals (hw : omegaSet w) (hk : ordinalSet κ) (ha : groundAlphabet κ K C)
    (ht : groundRules T κ C w) :
    groundClosedSets w A (fun U => ∀ i, belongs i D → belongs i U →
      ∀ j, belongs j D → belongs j U → groundIntervalClosed T C w i j U) := by
  let φ : Code 6 := allQ (impQ (belongsF 6 3) (impQ (belongsF 6 5)
    (groundIntervalClosedF 0 1 2 4 6 5)))
  apply groundClosedSets.indexed hw D A φ ![T,C,w,D]
    (fun i U => ∀ j, belongs j D → belongs j U → groundIntervalClosed T C w i j U) (by
      intro i U
      simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
        realize_belongs,realize_groundIntervalClosed]
      rfl)
  intro i hi
  apply groundClosedSets.indexed hw D A (groundIntervalClosedF 0 1 2 3 4 5) ![T,C,w,i]
    (groundIntervalClosed T C w i) (fun _ _ => realize_groundIntervalClosed _ _ _ _ _ _ _ _)
  intro j hj
  by_cases hij : isSubset i j
  · have ho := h.cuts.ordinal hk
    obtain ⟨P,R,_,hP,hR,_,hp⟩ := ht.order ha (h.bound hk hi) (ho.member hi).1
    obtain ⟨S,L,_,hS,hL,_,_⟩ := ht.order ha (h.bound hk hj) (ho.member hj).1
    obtain ⟨π,hπ,hu⟩ := ground_history_projection hS hP hij
    apply (h.threads hw hp.preorder (h.stage hi hP) (h.stage hj hS) hπ.1 L).imp
    intro U _ _ hc _ P' R' hp' S' L' hs' π' hπ'
    obtain ⟨rfl,rfl⟩ := (show groundLayer T C w i P R from ⟨hP,hR⟩).unique hp'
    obtain ⟨rfl,rfl⟩ := (show groundLayer T C w j S L from ⟨hS,hL⟩).unique hs'
    obtain rfl := hu π' hπ'
    exact hc
  · exact (groundClosedSets.pair hw A).imp (fun _ _ _ _ e => (hij e).elim)

theorem systems (hw : omegaSet w) (hk : ordinalSet κ) (ha : groundAlphabet κ K C)
    (ht : groundRules T κ C w)
    (hsep : ∀ i, ordinalSet i → isSubset i κ →
      ∀ P R, groundLayer T C w i P R → separativeOn P R)
    (hstep : groundClosedSets w A (fun U => ∀ i, belongs i κ → belongs i U →
      groundLayerAdvance T C w i U)) :
    groundClosedSets w A (groundMasterSystem T C w κ K) := by
  have cc := h.intervals hw hk ha ht
  have cs := h.supports hw hk
  have cn := groundClosedSets.binary hw A (isSuccessorF 0 2) (default : Fin 0 → M)
    (fun i _ j => isSuccessor i j) (fun _ _ _ => realize_isSuccessor _ _ _ _)
    (fun _ _ _ _ e e' => e.unique e')
  have cp := groundClosedSets.binary hw A (ordinalSetF 2 ⊓ isSuccessorF 2 0) (default : Fin 0 → M)
    (fun j _ i => ordinalSet i ∧ isSuccessor i j) (by
      intro _ _ _
      simp only [groundStep,BoundedFormula.realize_inf,realize_ordinalSet,realize_isSuccessor]
      rfl)
    (fun _ _ _ _ e e' => isSuccessor.injective e.1 e'.1 e.2 e'.2)
  have ch := groundClosedSets.binary hw A (groundHistoriesF 4 2 0 1) ![C,w]
    (fun i _ P => groundHistories P i C w) (fun _ _ _ => realize_groundHistories _ _ _ _ _ _)
    (fun _ _ _ _ e e' => extensionality fun x => (e x).trans (e' x).symm)
  apply (hstep.and hw (cc.and hw (cs.and hw (cn.and hw (cp.and hw ch))))).imp
  rintro U _ hu ⟨hstep',hc,hs,hn,hp,hh⟩
  refine ⟨hw,hk,ha,ht,hu,?_,?_,?_,hsep,hstep',?_⟩
  · intro i j hi hij
    exact ⟨fun e => hn i e i e j (h.cut _ (h.successor hk hi hij)) hij,
      fun e => hp j e j e i (h.cut _ ((h.cuts i).mpr (.inl hi))) ⟨hk.member hi,hij⟩⟩
  · intro i hi hiκ hiu P hP
    exact hh i hiu i hiu P (h.sets P (h.stage ((h.cut_iff hk hi).mpr hiκ) hP)) hP
  · intro i hi hiκ p e
    exact hs p ((h.stages p).mpr ⟨i,(h.cut_iff hk hi).mpr hiκ,e⟩)
  · intro i j hi hj hjκ hiu hju hij
    have hiκ : isSubset i κ := fun x e => hjκ x (hij _ e)
    exact hc i ((h.cut_iff hk hi).mpr hiκ) hiu j ((h.cut_iff hk hj).mpr hjκ) hju hij

end groundHistoryParameters
end Michael.Internal
