module

public import Michael.Forcing.GroundReplacement
public import Michael.Forcing.GroundModelOmega

/-!
# Transitive bounds for sets in an arbitrary ground

A trace is a set of pairs (i,y). Each pair either starts at (0,x) or
comes from an earlier pair (j,z) with i the successor of j and y in z.
Different branches may share a trace. At every natural number of the
model, all endpoints over all traces have a common internal bound.
Collection over the internal natural numbers and Separation then give
a transitive set containing x. All induction is inside the structure.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}

private def traceRule (x f i y : M) : Prop :=
  (isEmptySet i ∧ y = x) ∨
    ∃ j z, isSuccessor j i ∧ graphAt f j z ∧ belongs y z

private def traceRuleF (x f i y : Fin n) : Code n :=
  (isEmptySetF i ⊓ sameF y x) ⊔ exQ (exQ (
    isSuccessorF (Fin.last n).castSucc i.castSucc.castSucc ⊓
    (graphAtF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
     belongsF y.castSucc.castSucc (Fin.last (n+1)))))

private theorem realize_traceRule (x f i y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (traceRuleF x f i y).Realize a v ↔ traceRule (v x) (v f) (v i) (v y) := by
  simp only [traceRuleF, traceRule, exQ, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_isEmptySet, realize_same, realize_isSuccessor,
    realize_graphAt, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

private def reachable (x i y : M) : Prop :=
  ∃ f, graphAt f i y ∧ ∀ j z, graphAt f j z → traceRule x f j z

private def reachableF (x i y : Fin n) : Code n :=
  exQ (graphAtF (Fin.last n) i.castSucc y.castSucc ⊓ allQ (allQ (impQ
    (graphAtF (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2)))
    (traceRuleF x.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
      (Fin.last (n+1)).castSucc (Fin.last (n+2))))))

private theorem realize_reachable (x i y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (reachableF x i y).Realize a v ↔ reachable (v x) (v i) (v y) := by
  simp only [reachableF, reachable, exQ, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_graphAt, realize_traceRule, Fin.snoc_last, Fin.snoc_castSucc]

private def layerBound (x i A : M) : Prop :=
  ∀ y, reachable x i y → belongs y A

private def layerBoundF (x i A : Fin n) : Code n :=
  allQ (impQ (reachableF x.castSucc i.castSucc (Fin.last n))
    (belongsF (Fin.last n) A.castSucc))

private theorem realize_layerBound (x i A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (layerBoundF x i A).Realize a v ↔ layerBound (v x) (v i) (v A) := by
  simp only [layerBoundF, layerBound, allQ, impQ, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_reachable, realize_belongs,
    Fin.snoc_last, Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {x i j y z A : M}

private theorem reachable.start (x : M) (he : isEmptySet i) : reachable x i x := by
  obtain ⟨q,hq⟩ := pairCode_exists i x
  obtain ⟨f,hf⟩ := doubleton_exists q q
  refine ⟨f,⟨q,(hf q).mpr (.inl rfl),hq⟩,?_⟩
  rintro j z ⟨r,hr,hrp⟩
  obtain rfl := (singleton_iff.mpr hf r).mp hr
  obtain ⟨rfl,rfl⟩ := hq.inj hrp
  exact .inl ⟨he,rfl⟩

private theorem reachable.extend (h : reachable x i y) (hs : isSuccessor i j)
    (hz : belongs z y) : reachable x j z := by
  obtain ⟨f,hf,htrace⟩ := h
  obtain ⟨q,hq⟩ := pairCode_exists j z
  obtain ⟨d,hd⟩ := doubleton_exists q q
  obtain ⟨g,hg⟩ := ground_union₂ f d
  have keep {k u : M} (hu : graphAt f k u) : graphAt g k u := by
    obtain ⟨r,hr,hpair⟩ := hu
    exact ⟨r,(hg r).mpr (.inl hr),hpair⟩
  refine ⟨g,⟨q,(hg q).mpr (.inr ((hd q).mpr (.inl rfl))),hq⟩,?_⟩
  rintro k u ⟨r,hr,hpair⟩
  rcases (hg r).mp hr with hrf | hrd
  · rcases htrace k u ⟨r,hrf,hpair⟩ with hu | ⟨l,w,hl,hw,huw⟩
    · exact .inl hu
    · exact .inr ⟨l,w,hl,keep hw,huw⟩
  · obtain rfl := (singleton_iff.mpr hd r).mp hrd
    obtain ⟨rfl,rfl⟩ := hq.inj hpair
    exact .inr ⟨i,y,hs,keep hf,hz⟩

private theorem successor_injective {k : M} (h : isSuccessor i k) (h' : isSuccessor j k) :
    i = j := by
  rcases (h' i).mp ((h i).mpr (.inr rfl)) with hi | hi
  · rcases (h j).mp ((h' j).mpr (.inr rfl)) with hj | hj
    · obtain ⟨d,hd⟩ := doubleton_exists i j
      have hid := (hd i).mpr (.inl rfl)
      have hjd := (hd j).mpr (.inr rfl)
      obtain ⟨m,hm,hmin⟩ := ground_minimal (show ∃ x, belongs x d from ⟨i,hid⟩)
      rcases (hd m).mp hm with rfl | rfl
      · exact (hmin _ hj hjd).elim
      · exact (hmin _ hi hid).elim
    · exact hj.symm
  · exact hi

private theorem layerBound.zero (x : M) (he : isEmptySet i) : ∃ A, layerBound x i A := by
  obtain ⟨A,hA⟩ := doubleton_exists x x
  refine ⟨A,?_⟩
  rintro y ⟨f,hf,htrace⟩
  rcases htrace i y hf with ⟨_,rfl⟩ | ⟨j,_,hs,_⟩
  · exact (hA y).mpr (.inl rfl)
  · exact (he j ((hs j).mpr (.inr rfl))).elim

private theorem layerBound.succ (h : layerBound x i A) (hs : isSuccessor i j) :
    ∃ B, layerBound x j B := by
  obtain ⟨B,hB⟩ := ground_union A
  refine ⟨B,?_⟩
  rintro y ⟨f,hf,htrace⟩
  rcases htrace j y hf with ⟨he,_⟩ | ⟨k,z,hk,hz,hy⟩
  · exact (he i ((hs i).mpr (.inr rfl))).elim
  · obtain rfl := successor_injective hs hk
    exact (hB y).mpr ⟨z,h z ⟨f,hz,htrace⟩,hy⟩

private theorem layerBounds (x : M) {w : M} (hw : omegaSet w) :
    ∀ i, belongs i w → ∃ A, layerBound x i A := by
  let φ : Code 2 := exQ (layerBoundF 0 1 2)
  have hφ (i : M) :
      φ.Realize default (Fin.snoc (fun _ : Fin 1 => x) i) ↔ ∃ A, layerBound x i A := by
    simp only [φ, exQ, BoundedFormula.realize_ex, realize_layerBound]
    rfl
  intro i hi
  apply (hφ i).mp
  refine ground_omega_induction hw φ (fun _ => x) (fun _ he => (hφ _).mpr
    (layerBound.zero x he)) ?_ i hi
  intro j _ hj k hs
  obtain ⟨A,hA⟩ := (hφ _).mp hj
  exact (hφ k).mpr (hA.succ hs)


/-- Every set has a transitive set containing it in the model. -/
theorem ground_transitive_bound (x : M) : ∃ A, belongs x A ∧ transitiveSet A := by
  obtain ⟨w,hw⟩ := ground_omega M
  have hφ (i B : M) : (layerBoundF (0 : Fin 3) 1 2).Realize default
      (Fin.snoc (Fin.snoc (fun _ : Fin 1 => x) i) B) ↔ layerBound x i B := by
    rw [realize_layerBound]
    rfl
  obtain ⟨D,hD⟩ := ground_collection w (layerBoundF (0 : Fin 3) 1 2)
    (fun _ : Fin 1 => x) (fun i hi => (layerBounds x hw i hi).imp fun B hB => (hφ i B).mpr hB)
  obtain ⟨U,hU⟩ := ground_union D
  obtain ⟨A,hA⟩ := ground_separate U
    (exQ (belongsF 3 1 ⊓ reachableF 0 3 2)) ![x,w]
  have ha (y : M) : belongs y A ↔ belongs y U ∧ ∃ i, belongs i w ∧ reachable x i y := by
    simp only [hA, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_belongs, realize_reachable]
    rfl
  have into {i y : M} (hi : belongs i w) (hy : reachable x i y) : belongs y A := by
    obtain ⟨B,hB,hb⟩ := hD i hi
    exact (ha y).mpr ⟨(hU y).mpr ⟨B,hB,(hφ i B).mp hb y hy⟩,i,hi,hy⟩
  obtain ⟨e,he,he'⟩ := hw.1.1
  refine ⟨A,into he (reachable.start x he'),?_⟩
  intro y hy z hz
  obtain ⟨i,hi,hiy⟩ := ((ha y).mp hy).2
  obtain ⟨j,hj,hs⟩ := hw.1.2 i hi
  exact into hj (hiy.extend hs hz)

/-- Set induction for each definable predicate with parameters. The
predicate is supplied as a formula, so Separation is legitimate. -/
theorem ground_set_induction (φ : Code (n+1)) (v : Fin n → M)
    (step : ∀ x, (∀ y, belongs y x → φ.Realize default (Fin.snoc v y)) →
      φ.Realize default (Fin.snoc v x)) (x : M) :
    φ.Realize default (Fin.snoc v x) := by
  obtain ⟨A,hx,ha⟩ := ground_transitive_bound x
  obtain ⟨D,hD⟩ := ground_separate A (notQ φ) v
  simp only [notQ, BoundedFormula.realize_not] at hD
  by_contra hn
  obtain ⟨y,hy,hmin⟩ := ground_minimal (show ∃ z, belongs z D from ⟨x,(hD x).mpr ⟨hx,hn⟩⟩)
  obtain ⟨hyA,hny⟩ := (hD y).mp hy
  apply hny
  apply step
  intro z hz
  by_contra hbad
  exact hmin z hz ((hD z).mpr ⟨ha y hyA z hz,hbad⟩)

end Michael.Internal
