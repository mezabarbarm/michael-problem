module

public import Michael.First.GroundLabelCenters
public import Michael.Forcing.GroundMaster

/-!
# Local operations for fusion and closure under dense refinements

A child chosen for a request (s,j) meets the dense test, agrees with
some point of the terminal family through j digits, and lies in the
requested cylinder if the terminal family meets it.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelRequest (w A v : M) : Prop :=
  groundFiniteSequence v A w ∧ groundLabelIndependent v

def groundLabelRequestF (w A v : Fin n) : Code n :=
  groundFiniteSequenceF v A w ⊓ groundLabelIndependentF v

theorem realize_groundLabelRequest (w A v : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRequestF w A v).Realize env vec ↔ groundLabelRequest (vec w) (vec A) (vec v) := by
  simp only [groundLabelRequestF, groundLabelRequest, BoundedFormula.realize_inf,
    realize_groundFiniteSequence, realize_groundLabelIndependent]

def groundLabelNear (C j Q : M) : Prop :=
  ∀ y, belongs y Q → ∃ x, belongs x C ∧ samePrefix x y j

def groundLabelNearF (C j Q : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) Q.castSucc) (exQ (belongsF (Fin.last (n+1))
    C.castSucc.castSucc ⊓ samePrefixF (Fin.last (n+1)) (Fin.last n).castSucc
    j.castSucc.castSucc)))

theorem realize_groundLabelNear (C j Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelNearF C j Q).Realize env vec ↔ groundLabelNear (vec C) (vec j) (vec Q) := by
  simp only [groundLabelNearF, groundLabelNear, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_belongs, realize_samePrefix, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelApproach (C s j Q : M) : Prop :=
  groundLabelNear C j Q ∧ (groundLabelHits C s → ∀ y, belongs y Q → isSubset s y)

def groundLabelApproachF (C s j Q : Fin n) : Code n :=
  groundLabelNearF C j Q ⊓ impQ (groundLabelHitsF C s) (allQ (impQ (belongsF (Fin.last n)
    Q.castSucc) (isSubsetF s.castSucc (Fin.last n))))

theorem realize_groundLabelApproach (C s j Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelApproachF C s j Q).Realize env vec ↔ groundLabelApproach (vec C) (vec s) (vec j)
      (vec Q) := by
  simp only [groundLabelApproachF, groundLabelApproach, impQ, allQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_all, realize_groundLabelNear,
    realize_groundLabelHits, realize_belongs, realize_isSubset, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelRefinement (D H G P C s j Q : M) : Prop :=
  belongs Q D ∧ belongs Q H ∧ belongs Q G ∧ isSubset Q P ∧ groundLabelApproach C s j Q

def groundLabelRefinementF (D H G P C s j Q : Fin n) : Code n :=
  belongsF Q D ⊓ (belongsF Q H ⊓ (belongsF Q G ⊓ (isSubsetF Q P ⊓ groundLabelApproachF C s j Q)))

theorem realize_groundLabelRefinement (D H G P C s j Q : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelRefinementF D H G P C s j Q).Realize env vec ↔ groundLabelRefinement (vec D) (vec
      H) (vec G) (vec P) (vec C) (vec s) (vec j) (vec Q) := by
  simp only [groundLabelRefinementF, groundLabelRefinement, BoundedFormula.realize_inf,
    realize_belongs, realize_isSubset, realize_groundLabelApproach]

def groundLabelChoices (w D H E P C : M) : Prop :=
  ∀ G, belongs G E → ∀ s, groundFiniteSequence s w w → ∀ j, belongs j w → ∃ Q,
    groundLabelRefinement D H G P C s j Q

def groundLabelChoicesF (w D H E P C : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  let l4 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) E.castSucc) (allQ (impQ (groundFiniteSequenceF (Fin.last
    (n+1)) w.castSucc.castSucc w.castSucc.castSucc) (allQ (impQ (belongsF (Fin.last (n+2)) (l3 w))
    (exQ (groundLabelRefinementF (l4 D) (l4 H) (l3 (Fin.last n)) (l4 P) (l4 C) (Fin.last
    (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc (Fin.last (n+3)))))))))

theorem realize_groundLabelChoices (w D H E P C : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelChoicesF w D H E P C).Realize env vec ↔ groundLabelChoices (vec w) (vec D) (vec H)
      (vec E) (vec P) (vec C) := by
  simp only [groundLabelChoicesF, groundLabelChoices, allQ, impQ, exQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, realize_belongs,
    realize_groundFiniteSequence, realize_groundLabelRefinement, Fin.snoc_last, Fin.snoc_castSucc]

def groundLabelClosedUnder (w A d X D H E : M) : Prop :=
  ∀ P, belongs P H → belongs P D → ∀ v, groundLabelRequest w A v → ∃ C, groundLabelCenter w A d X v P
    C ∧ groundLabelChoices w D H E P C

def groundLabelClosedUnderF (w A d X D H E : Fin n) : Code n :=
  let l3 := fun {m : ℕ} (b : Fin m) => b.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) H.castSucc) (impQ (belongsF (Fin.last n) D.castSucc) (allQ
    (impQ (groundLabelRequestF w.castSucc.castSucc A.castSucc.castSucc (Fin.last (n+1))) (exQ
    (groundLabelCenterF (l3 w) (l3 A) (l3 d) (l3 X) (Fin.last (n+1)).castSucc (Fin.last
    n).castSucc.castSucc (Fin.last (n+2)) ⊓ groundLabelChoicesF (l3 w) (l3 D) (l3 H) (l3 E)
    (Fin.last n).castSucc.castSucc (Fin.last (n+2))))))))

theorem realize_groundLabelClosedUnder (w A d X D H E : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelClosedUnderF w A d X D H E).Realize env vec ↔ groundLabelClosedUnder (vec w) (vec
      A) (vec d) (vec X) (vec D) (vec H) (vec E) := by
  simp only [groundLabelClosedUnderF, groundLabelClosedUnder, allQ, impQ, exQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_belongs, realize_groundLabelRequest,
    realize_groundLabelCenter, realize_groundLabelChoices, Fin.snoc_last, Fin.snoc_castSucc]

variable {w A d X D R H E C P Q V G v j k s t z : M}

theorem groundLabelApproach.mono (h : groundLabelApproach C s j P)
    (hq : isSubset Q P) : groundLabelApproach C s j Q :=
  ⟨fun y hy => h.1 y (hq y hy),fun hs y hy => h.2 hs y (hq y hy)⟩

theorem groundLabelNear.hits [M ⊨ ZFC.theory] (h : groundLabelNear C j Q) (hs : functionGraph s k w)
    (hk : isSubset k j) (hhit : groundLabelHits Q s) : groundLabelHits C s := by
  obtain ⟨y,hy,hsy⟩ := hhit
  obtain ⟨x,hx,hxy⟩ := h y hy
  refine ⟨x,hx,?_⟩
  intro p hp
  obtain ⟨i,hi,a,_,hp'⟩ := hs.1 p hp
  exact (graphAt_iff hp' x).mp ((hxy i (hk i hi) a).mpr ⟨p,hsy p hp,hp'⟩)

variable [M ⊨ ZFC.theory]

omit [M ⊨ ZFC.theory] in
theorem groundLabelRequest.empty (hw : omegaSet w) (he : isEmptySet v) : groundLabelRequest w A v := by
  obtain ⟨i,hi,hi'⟩ := hw.1.1
  exact ⟨⟨i,hi,fun z hz => (he z hz).elim,fun z hz => (hi' z hz).elim⟩,
    fun _ _ _ _ ⟨p,hp,_⟩ => (he p hp).elim⟩

theorem groundLabelCenter.nonempty (h : groundLabelSpace w A d X)
    (hp : groundLabelCondition w A d X P) (hv : groundLabelRequest w A v)
    (hc : groundLabelCenter w A d X v P C) : ∃ x, belongs x C :=
  hc.2.1.nonempty h hv.1 (fun x hx => hp.1.1 x (hc.1 x hx))

theorem groundLabelCenter.approach (h : groundLabelOrder w A d X D R)
    (hp : belongs P D) (hv : groundLabelRequest w A v) (hc : groundLabelCenter w A d X v P C)
    (hs : groundFiniteSequence s w w) (hj : belongs j w) :
    ∃ Q, graphAt R Q P ∧ groundLabelApproach C s j Q := by
  have hcond := (h.2.1 _).mp hp
  obtain ⟨x,hx,hxs⟩ : ∃ x, belongs x C ∧ (groundLabelHits C s → isSubset s x) := by
    by_cases hex : groundLabelHits C s
    · obtain ⟨x,hx,hxs⟩ := hex
      exact ⟨x,hx,fun _ => hxs⟩
    · obtain ⟨x,hx⟩ := hc.nonempty h.1 hcond hv
      exact ⟨x,hx,fun he => (hex he).elim⟩
  obtain ⟨k,hk,hs⟩ := hs
  obtain ⟨m,hm,hjm,hkm⟩ := h.1.1.bound_step hj hk
  have hxp := hc.1 _ hx
  have hfx : functionOn x w := ⟨w,h.1.label (hcond.1.1 _ hxp)⟩
  obtain ⟨t,ht,htx⟩ := groundFiniteSequence.restrict (h.1.label (hcond.1.1 _ hxp))
    (h.1.1.transitive _ hm) hm
  obtain ⟨Q,hqp,hq⟩ := h.refine hp ht ⟨x,hxp,htx.2⟩
  refine ⟨Q,hqp,?_,?_⟩
  · intro y hy
    obtain ⟨hyp,hty⟩ := (hq _).mp hy
    have hfy : functionOn y w := ⟨w,h.1.label (hcond.1.1 _ hyp)⟩
    have htr : groundRestriction t y m := ⟨htx.1,hty⟩
    exact ⟨x,hx,fun i hi a => (htx.at_iff hfx (hjm i hi) a).symm.trans
      (htr.at_iff hfy (hjm i hi) a)⟩
  · intro hhit y hy
    have hsr : groundRestriction s x k := ⟨⟨w,hs⟩,hxs hhit⟩
    have hst := (hsr.nested htx hfx ((h.1.1.member_ordinal hm).1 _ hkm)).2
    exact fun p hp => ((hq y).mp hy).2 p (hst p hp)

theorem groundLabelCenter.refine (h : groundLabelOrder w A d X D R)
    (hp : belongs P D) (hv : groundLabelRequest w A v) (hc : groundLabelCenter w A d X v P C)
    (hg : groundDense D R G) (hs : groundFiniteSequence s w w) (hj : belongs j w) :
    ∃ Q, groundLabelRefinement D D G P C s j Q := by
  obtain ⟨V,hv',ha⟩ := hc.approach h hp hv hs hj
  obtain ⟨Q,hq,hqv⟩ := hg.2 V ((h.2.2.at_iff _ _).mp hv').1
  have hsub := ((h.2.2.at_iff Q V).mp hqv).2.2
  have hvp := ((h.2.2.at_iff V P).mp hv').2.2
  exact ⟨Q,hg.1 _ hq,hg.1 _ hq,hq,fun y hy => hvp y (hsub y hy),ha.mono hsub⟩

theorem groundLabelOrder.closed_under (h : groundLabelOrder w A d X D R)
    (he : groundDenseFamily D R E) : groundLabelClosedUnder w A d X D D E := by
  intro P _ hp v hv
  obtain ⟨C,hc⟩ := ((h.2.1 _).mp hp).center h.1 hv.1 hv.2
  exact ⟨C,hc,fun G hg _ hs _ hj => hc.refine h hp hv (he G hg) hs hj⟩

end Michael.Internal
