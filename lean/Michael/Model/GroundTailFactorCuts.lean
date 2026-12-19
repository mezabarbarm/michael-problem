module

public import Michael.Model.GroundTailFactorSequence
public import Michael.Model.GroundSumSeparation

/-!
# Detecting the separative order of an actual tail on bounded cuts

The generic need not admit a countable lower bound.  Instead, form one
old set of projections of witnesses to bounded failure and avoid it.
After a single strengthening at the base this gives ordinary order, by
separativity of each old bounded stage.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

variable {T C γ β δ w κ K X Y t W₀ I v q p : M}

/-- A single avoidable old set captures every bounded failure. No
reference to the generic occurs in the definition of that set. -/
theorem GroundGeneric.uniform_bounded_refinements (hg : GroundGeneric P R G)
    (ho : forcingOrder P R b) (π L T δ q p : M)
    (h : ∀ r a, graphAt π r a → a ∈ G → graphAt L r q → ∀ i, belongs i δ →
      ∃ z, graphAt L z r ∧ groundHistoryLE T i z p) :
    ∃ v ∈ G, ∀ r a, graphAt π r a → graphAt R a v → graphAt L r q → ∀ i, belongs i δ →
      ∃ z, graphAt L z r ∧ groundHistoryLE T i z p := by
  let φ : Code 7 := exQ (graphAtF 0 7 6 ⊓ (graphAtF 1 7 4 ⊓
    exQ (belongsF 8 3 ⊓ notQ (exQ (graphAtF 1 9 7 ⊓ groundHistoryLEF 2 8 9 5)))))
  obtain ⟨B,hB⟩ := ground_separate P φ ![π,L,T,δ,q,p]
  have bad (a : M) : belongs a B ↔ belongs a P ∧
      ∃ r, graphAt π r a ∧ graphAt L r q ∧ ∃ i, belongs i δ ∧
        ¬∃ z, graphAt L z r ∧ groundHistoryLE T i z p := by
    simp only [hB,φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_not,realize_graphAt,realize_belongs,realize_groundHistoryLE]
    rfl
  rcases hg.meet_or_avoid ho.preorder B with ⟨a,ha,he⟩ | ⟨v,hv,he⟩
  · obtain ⟨_,r,hra,hrq,i,hi,hn⟩ := (bad a).mp he
    exact (hn (h r a hra ha hrq i hi)).elim
  · refine ⟨v,hv,?_⟩
    intro r a hra hav hrq i hi
    by_contra hn
    exact he a hav ((bad _).mpr ⟨(ho.2.1 _ _ hav).1,r,hra,hrq,i,hi,hn⟩)

/-- Reading the comparison at a bounded stage without recomputing
either history. -/
theorem groundHistoryLE.short_of_cut {r z j : M}
    (h : groundHistoryLE T β r z)
    (hr : groundRestriction r q β) (hz : groundRestriction z p β)
    (hq : functionOn q δ) (hp : functionOn p δ)
    (hβ : transitiveSet β) (hj : isSubset j β) : groundHistoryLE T j q p := by
  intro i hi a x y ha hx hy
  have hiβ := hj _ hi
  exact h i hiβ a x y (ha.nested hr hq (hβ _ hiβ))
    ((hr.at_iff hq hiβ x).mpr hx) ((hz.at_iff hp hiβ y).mpr hy)

/-- The old generic is fixed. For each i, there may be a different
larger cut and a different presentation of its actual quotient. -/
def GroundCofinalTailOrder (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
    (T C w γ δ q p : M) : Prop :=
  ∀ i, belongs i δ → ∃ β A B ρ, belongs β δ ∧ belongs i β ∧ isSubset γ β ∧
    groundLayer T C w β A B ∧ groundHistoryProjection ρ A P γ ∧
    ∃ U V, GroundFactor hg ho ρ A B U V ∧
    ∃ r s, groundRestriction r q β ∧ groundRestriction s p β ∧
      ∀ u, graphAt V u (hg.embed ho r) → groundCompatible V u (hg.embed ho s)

theorem GroundFactor.bounded_refinements (k : GroundFactor hg ho π S L Q Z)
    (hl : groundLayer T C w δ S L) (hπ : groundHistoryProjection π S P γ)
    (hs : groundIndexSystem w W₀ K κ I C) (ht : groundRules T κ C w)
    (hδ : ordinalSet δ) (hδκ : isSubset δ κ) (hp : belongs p S)
    (he : GroundCofinalTailOrder hg ho T C w γ δ q p) :
    ∃ v ∈ G, ∀ r a, graphAt π r a → graphAt R a v → graphAt L r q → ∀ i, belongs i δ →
      ∃ z, graphAt L z r ∧ groundHistoryLE T i z p := by
  apply hg.uniform_bounded_refinements ho
  intro r a hra ha hrq i hi
  obtain ⟨β,A,B,ρ,hβ,hiβ,hγβ,hβl,hρ,U,V,k',d,s,hd,hs',hle⟩ := he i hi
  have hβδ := hδ.1 _ hβ
  have hβo := hδ.member hβ
  obtain ⟨τ,hτ,_⟩ := ground_history_projection hl.1 hβl.1 hβδ
  have proj := hτ.projection hs.omega hs.alphabet ht hδκ hβδ hβo.1 hl.1 hβl.1 hl.2 hβl.2
  obtain ⟨hr,hq,_⟩ := (hl.2.at_iff _ _).mp hrq
  obtain ⟨u,hu,hru,_⟩ := hτ.1.2 r hr
  have hua := (hπ.2 _ _ hra).nested (hτ.2 _ _ hru) ((hl.1 _).mp hr).1.1 hγβ
  have hact := k'.active.mpr ⟨a,ha,(hρ.at_iff hβl.1 hu a).mpr hua⟩
  have hud := proj.mono hru ((hτ.at_iff hl.1 hq d).mpr hd) hrq
  obtain ⟨m,hmu,hms⟩ := hle _ (k'.up hact hud)
  obtain ⟨l,_,_,_,rfl⟩ := (k'.carrier m).mp (k'.preorder.2.1 _ _ hmu).1
  obtain ⟨z,hzr,hzl⟩ := proj.lift hru (k'.down hmu)
  have hls := ((hβl.2.at_iff _ _).mp (k'.down hms)).2.2
  have hz := ((hl.1 _).mp (k.order.2.1 _ _ hzr).1).1.1
  exact ⟨z,hzr,hls.short_of_cut (hτ.2 _ _ hzl) hs' hz ((hl.1 _).mp hp).1.1 hβo.1
    (hβo.1 _ hiβ)⟩

variable [Countable M]

/-- All old bounded comparisons become literal at once after refining
the projection. Cofinality, not countable directedness, is used. -/
theorem groundSumIteration.reflect_tail_cuts (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hl : groundLayer T C w δ S L) (hπ : groundHistoryProjection π S P γ)
    (k : GroundFactor hg ho π S L Q Z)
    (hδ : ordinalSet δ) (hδκ : isSubset δ κ) (hp : belongs p S)
    (he : GroundCofinalTailOrder hg ho T C w γ δ q p) :
    ∃ v ∈ G, ∀ r a, graphAt π r a → graphAt R a v → graphAt L r q → graphAt L r p := by
  obtain ⟨v,hv,hv'⟩ := k.bounded_refinements hl hπ hs h.1 hδ hδκ hp he
  refine ⟨v,hv,?_⟩
  intro r a hra hav hrq
  have hr := (k.order.2.1 _ _ hrq).1
  have hrH := (hl.1 _).mp hr
  have hpH := (hl.1 _).mp hp
  apply (hl.2.at_iff _ _).mpr
  refine ⟨hr,hp,?_⟩
  intro i hi u x y hu hx hy
  obtain ⟨β,A,B,ρ,hβ,hiβ,_,hβl,_⟩ := he i hi
  have hβδ := hδ.1 _ hβ
  have hβo := hδ.member hβ
  have hβκ : isSubset β κ := fun _ h => hδκ _ (hβδ _ h)
  obtain ⟨τ,hτ,_⟩ := ground_history_projection hl.1 hβl.1 hβδ
  have proj := hτ.projection hs.omega hs.alphabet h.1 hδκ hβδ hβo.1 hl.1 hβl.1 hl.2 hβl.2
  obtain ⟨d,hd,hrd,_⟩ := hτ.1.2 r hr
  obtain ⟨s,hs',hps,_⟩ := hτ.1.2 p hp
  have hds : graphAt B d s := by
    by_contra hn
    obtain ⟨e,_,hed,hno⟩ := h.separative hs hβκ hβo.1 hβl.1 hβl.2 d s hd hs' hn
    obtain ⟨l,hlr,hle⟩ := proj.lift hrd hed
    obtain ⟨b,_,hlb,_⟩ := hπ.1.2 _ (k.order.2.1 _ _ hlr).1
    have hbv := ho.2.2.1 _ _ _ (k.projection.mono hlb hra hlr) hav
    obtain ⟨z,hzl,hz⟩ := hv' l b hlb hbv (k.order.2.2 _ _ _ hlr hrq) β hβ
    obtain ⟨m,hm,hzm,_⟩ := hτ.1.2 _ (k.order.2.1 _ _ hzl).1
    exact hno m hm (proj.mono hzm hle hzl) ((hβl.2.at_iff _ _).mpr
      ⟨hm,hs',hz.restrict (fun _ h => h) (hτ.2 _ _ hzm) (hτ.2 _ _ hps)⟩)
  exact ((hβl.2.at_iff _ _).mp hds).2.2 i hiβ u x y
    (hu.nested (hτ.2 _ _ hrd) hrH.1.1 (hβo.1 _ hiβ))
    (((hτ.2 _ _ hrd).at_iff hrH.1.1 hiβ x).mpr hx)
    (((hτ.2 _ _ hps).at_iff hpH.1.1 hiβ y).mpr hy)

/-- The separative comparison on the whole quotient is already implied
by its restrictions to cofinally many actual bounded quotients. -/
theorem groundSumIteration.below_of_tail_cuts (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hl : groundLayer T C w δ S L) (hπ : groundHistoryProjection π S P γ)
    (k : GroundFactor hg ho π S L Q Z)
    (hδ : ordinalSet δ) (hδκ : isSubset δ κ) (hp : belongs p S)
    (he : GroundCofinalTailOrder hg ho T C w γ δ q p) :
    ∀ u, graphAt Z u (hg.embed ho q) → groundCompatible Z u (hg.embed ho p) := by
  obtain ⟨v,hv,hv'⟩ := h.reflect_tail_cuts hs hl hπ k hδ hδκ hp he
  intro u hu
  obtain ⟨r,a,hra,ha,rfl⟩ := (k.carrier u).mp (k.preorder.2.1 _ _ hu).1
  obtain ⟨d,hd,hda,hdv⟩ := hg.directed ha hv
  obtain ⟨l,hlr,hld⟩ := k.projection.lift hra hda
  have hact := k.active.mpr ⟨d,hd,hld⟩
  exact ⟨_,k.up hact hlr,k.up hact (hv' l d hld hdv (k.order.2.2 _ _ _ hlr (k.down hu)))⟩

end Michael.Internal
