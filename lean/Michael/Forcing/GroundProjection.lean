module

public import Michael.Forcing.GroundRuleRecursion

/-!
# Internal history projections and their generic filters

The restriction map between the two sets of histories is itself a graph
in the ground. Strengthenings lift by splicing and weakenings lift by
padding with blank letters. Consequently the direct image of a generic
filter already is an upward closed generic filter on the smaller order.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {T U κ K C w i A p q r a b F H Q R S : M}

def groundHistoryProjection (F H Q A : M) : Prop :=
  functionGraph F H Q ∧ ∀ p a, graphAt F p a → groundRestriction a p A

def groundHistoryProjectionF (F H Q A : Fin n) : Code n :=
  functionGraphF F H Q ⊓ allQ (allQ (impQ
    (graphAtF F.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (groundRestrictionF (Fin.last (n+1)) (Fin.last n).castSucc A.castSucc.castSucc)))

theorem realize_groundHistoryProjection (F H Q A : Fin n) (d : Empty → M) (v : Fin n → M) :
    (groundHistoryProjectionF F H Q A).Realize d v ↔
      groundHistoryProjection (v F) (v H) (v Q) (v A) := by
  simp only [groundHistoryProjectionF, groundHistoryProjection, allQ, impQ,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_functionGraph, realize_graphAt, realize_groundRestriction,
    Fin.snoc_last, Fin.snoc_castSucc]

/-- Both lifting clauses specify the exact value of the projection. -/
structure GroundProjection (F H R Q S : M) : Prop where
  graph : functionGraph F H Q
  mono : ∀ {p q a b}, graphAt F p a → graphAt F q b → graphAt R p q → graphAt S a b
  lift : ∀ {p a b}, graphAt F p a → graphAt S b a → ∃ r, graphAt R r p ∧ graphAt F r b
  above : ∀ {p a b}, graphAt F p a → graphAt S a b → ∃ r, graphAt R p r ∧ graphAt F r b

variable [M ⊨ ZFC.theory]

theorem groundHistoryOrder.restrictTables (hR : groundHistoryOrder R H T i)
    (hT : functionOn T κ) (hU : groundRestriction U T i) : groundHistoryOrder R H U i := by
  intro z
  simp only [hR z,groundHistoryLE.congr (fun _ hj => hU.at_iff hT hj)]

theorem groundHistoryProjection.at_iff (hF : groundHistoryProjection F H Q A)
    (hH : groundHistories H i C w) (hp : belongs p H) (a : M) :
    graphAt F p a ↔ groundRestriction a p A := by
  refine ⟨hF.2 p a,fun ha => ?_⟩
  obtain ⟨b,_,hb,_⟩ := hF.1.2 p hp
  exact (hF.2 p b hb).unique ((hH p).mp hp).1.1 ha ▸ hb

theorem ground_history_projection (hH : groundHistories H i C w) (hQ : groundHistories Q A C w)
    (ha : isSubset A i) : ∃! F, groundHistoryProjection F H Q A := by
  obtain ⟨B,F,hF,h⟩ := ground_function H (groundRestrictionF 2 1 0) ![A]
    (fun p hp => by
      simp only [realize_groundRestriction]
      exact ((hH p).mp hp).1.1.restrict ha)
  simp only [realize_groundRestriction] at h
  have hb : isSubset B Q := by
    intro a hb
    obtain ⟨p,hp,hpa⟩ := hF.2 a hb
    have hr : groundRestriction a p A := (h p hp a).mp hpa
    exact (hQ a).mpr (hr.history ((hH p).mp hp))
  have hf : functionOn F H := ⟨B,hF.1⟩
  have hp : groundHistoryProjection F H Q A :=
    ⟨hF.1.widen hb,fun p a hpa => (h p (hf.domain hpa) a).mp hpa⟩
  refine ⟨F,hp,?_⟩
  intro G hg
  have hg' : functionOn G H := ⟨Q,hg.1⟩
  exact hg'.ext hf fun _ hx a => (hg.at_iff hH hx a).trans (hp.at_iff hH hx a).symm

/-- Strengthening a prefix and keeping all remaining letters strengthens
the full history. -/
theorem groundRules.lift (hT : groundRules T κ C w) (hi : isSubset i κ)
    (ha : isSubset A i) (ha' : transitiveSet A) (hp : groundHistory p i C w)
    (hap : groundRestriction a p A) (hr : groundSplice r p b i A)
    (hr' : groundHistory r i C w) (hle : groundHistoryLE T A b a) : groundHistoryLE T i r p := by
  intro j hj u x y hu hx hy
  by_cases hja : belongs j A
  · have hub := hr.restrict_inside hu
      (fun k hk => ha k (ha' j hja k hk)) (ha' j hja)
    exact hle j hja u x y hub ((hr.inside hj hja x).mp hx)
      ((hap.at_iff hp.1.1 hja y).mpr hy)
  · have hu' := hu.history hr'
    obtain rfl := hp.1.1.single ((hr.outside hj hja x).mp hx) hy
    obtain ⟨Y,hY,hxY⟩ := hp.1.2 j x hy
    obtain ⟨t,ht,_⟩ := hT.1.entry (hi j hj)
    exact ⟨t,ht,(hT.2 j t ht u hu' Y hY x hxY).1⟩

/-- A padded upper bound of the restriction is an upper bound of p. -/
theorem groundRules.pad_above (hT : groundRules T κ C w) (hi : isSubset i κ)
    (ha' : transitiveSet A) (hp : groundHistory p i C w) (hr : groundHistory r i C w)
    (hap : groundRestriction a p A) (hbr : groundRestriction b r A)
    (he : ∀ j x, ¬ belongs j A → graphAt r j x → isEmptySet x)
    (hle : groundHistoryLE T A a b) : groundHistoryLE T i p r := by
  intro j hj u x y hu hx hy
  by_cases hja : belongs j A
  · have hua : groundRestriction u a j := by
      refine ⟨hu.1,?_⟩
      intro z hz
      obtain ⟨_,hf⟩ := hu.1
      obtain ⟨k,hk,v,_,hpair⟩ := hf.1 z hz
      exact (graphAt_iff hpair a).mp ((hap.at_iff hp.1.1 (ha' j hja k hk) v).mpr
        ⟨z,hu.2 z hz,hpair⟩)
    exact hle j hja u x y hua ((hap.at_iff hp.1.1 hja x).mpr hx)
      ((hbr.at_iff hr.1.1 hja y).mpr hy)
  · obtain ⟨Y,hY,hxY⟩ := hp.1.2 j x hx
    obtain ⟨t,ht,_⟩ := hT.1.entry (hi j hj)
    exact ⟨t,ht,(hT.2 j t ht u (hu.history hp) Y hY x hxY).2.1 y (he j y hja hy)⟩

theorem groundHistoryProjection.projection (hF : groundHistoryProjection F H Q A)
    (hw : omegaSet w) (hC : groundAlphabet κ K C) (hT : groundRules T κ C w)
    (hi : isSubset i κ) (ha : isSubset A i) (ha' : transitiveSet A)
    (hH : groundHistories H i C w) (hQ : groundHistories Q A C w)
    (hR : groundHistoryOrder R H T i) (hS : groundHistoryOrder S Q T A) :
    GroundProjection F H R Q S := by
  have hf : functionOn F H := ⟨Q,hF.1⟩
  refine ⟨hF.1,?_,?_,?_⟩
  · intro p q a b hpa hqb hpq
    obtain ⟨hp,hq,h⟩ := (hR.at_iff p q).mp hpq
    exact (hS.at_iff a b).mpr ⟨hF.1.value hp hpa,hF.1.value hq hqb,
      h.restrict ha (hF.2 p a hpa) (hF.2 q b hqb)⟩
  · intro p a b hpa hba
    obtain ⟨hb,_,hle⟩ := (hS.at_iff b a).mp hba
    have hp := hf.domain hpa
    have hp' := (hH p).mp hp
    obtain ⟨r,⟨hr,hr',hbr⟩,_⟩ := hp'.replace ((hQ b).mp hb) hw ha
    have hrH := (hH r).mpr hr'
    exact ⟨r,(hR.at_iff r p).mpr ⟨hrH,hp,
      hT.lift hi ha ha' hp' (hF.2 p a hpa) hr hr' hle⟩,(hF.at_iff hH hrH b).mpr hbr⟩
  · intro p a b hpa hab
    obtain ⟨_,hb,hle⟩ := (hS.at_iff a b).mp hab
    have hp := hf.domain hpa
    obtain ⟨r,⟨hr,hbr,he,_⟩,_⟩ := ((hQ b).mp hb).extend hw hC hi ha
    have hrH := (hH r).mpr hr
    exact ⟨r,(hR.at_iff p r).mpr ⟨hp,hrH,
      hT.pad_above hi ha' ((hH p).mp hp) hr (hF.2 p a hpa) hbr he hle⟩,
      (hF.at_iff hH hrH b).mpr hbr⟩

/-- The inverse image is formed in the ground, which is needed for the
meeting clause of genericity. -/
theorem GroundProjection.dense {D : M} (hF : GroundProjection F H R Q S)
    (hR : preorderOn H R) (hD : groundDense Q S D) :
    ∃ E, groundDense H R E ∧ ∀ p, belongs p E ↔
      belongs p H ∧ ∃ a, graphAt F p a ∧ belongs a D := by
  obtain ⟨E,hE⟩ := ground_separate H (exQ (graphAtF 0 2 3 ⊓ belongsF 3 1)) ![F,D]
  have he (p : M) : belongs p E ↔ belongs p H ∧ ∃ a, graphAt F p a ∧ belongs a D := by
    simp only [hE,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs]
    rfl
  refine ⟨E,⟨fun _ h => ((he _).mp h).1,?_⟩,he⟩
  intro p hp
  obtain ⟨a,ha,hpa,_⟩ := hF.graph.2 p hp
  obtain ⟨b,hb,hba⟩ := hD.2 a ha
  obtain ⟨r,hrp,hrb⟩ := hF.lift hpa hba
  exact ⟨r,(he r).mpr ⟨(hR.2.1 r p hrp).1,b,hrb,hb⟩,hrp⟩

/-- The full direct image is generic for the shorter history order.
No assumption of external countability is needed for the projection. -/
theorem GroundGeneric.project {G : Set M} (hg : GroundGeneric H R G)
    (hR : preorderOn H R) (hF : GroundProjection F H R Q S) :
    GroundGeneric Q S {a | ∃ p ∈ G, graphAt F p a} := by
  constructor
  · rintro a ⟨p,hp,hpa⟩
    exact hF.graph.value (hg.domain hp) hpa
  · obtain ⟨p,hp⟩ := hg.nonempty
    obtain ⟨a,_,hpa,_⟩ := hF.graph.2 p (hg.domain hp)
    exact ⟨a,p,hp,hpa⟩
  · rintro a b ⟨p,hp,hpa⟩ hab
    obtain ⟨r,hpr,hrb⟩ := hF.above hpa hab
    exact ⟨r,hg.upward hp hpr,hrb⟩
  · rintro a b ⟨p,hp,hpa⟩ ⟨q,hq,hqb⟩
    obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hp hq
    obtain ⟨c,_,hrc,_⟩ := hF.graph.2 r (hg.domain hr)
    exact ⟨c,⟨r,hr,hrc⟩,hF.mono hrc hpa hrp,hF.mono hrc hqb hrq⟩
  · intro D hD
    obtain ⟨E,hE,he⟩ := hF.dense hR hD
    obtain ⟨p,hp,hpe⟩ := hg.meet E hE
    obtain ⟨_,a,hpa,ha⟩ := (he p).mp hpe
    exact ⟨a,⟨p,hp,hpa⟩,ha⟩

end Michael.Internal
