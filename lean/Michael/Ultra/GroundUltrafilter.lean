module

public import Michael.Ultra.GroundFilterBasis
public import Michael.Ultra.FilterQuotient

/-!
# Extending a filter basis inside any prescribed model of ZFC

Recursion over a well-order of the internal power set builds an
increasing chain. The least bad index argument uses a set of the
model, so the well-order need not be externally well-founded.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {Ω B Q R f g X Y F G : M}

/-- Each entry of f is the filter obtained after considering X. -/
private def filterRun (Q R B f : M) : Prop :=
  functionOn f Q ∧ ∀ X F, graphAt f X F → ∃ D g, groundPredecessors R X D ∧
    functionOn g D ∧ isSubset g f ∧ groundFilterStep Q B X g F

variable [M ⊨ ZFC.theory]

private theorem filterRun.exists_run (hr : groundWellOrder Q R) (B : M) :
    ∃ f, filterRun Q R B f := by
  let φ : Code 5 := groundFilterStepF 0 1 2 3 4
  have he (X g F : M) : groundStep φ ![Q,B] X g F ↔ groundFilterStep Q B X g F :=
    realize_groundFilterStep _ _ _ _ _ _ _
  obtain ⟨f,⟨hf,hs⟩,_⟩ := ground_wellOrder_recursion Q R hr φ ![Q,B] (by
    intro X _ D g _ _
    simp only [he]
    exact ground_filter_step Q B X g)
  simp only [orderedEntries,he] at hs
  exact ⟨f,hf,hs⟩

omit [M ⊨ ZFC.theory] in
private theorem filterRun.sub (h : filterRun Q R B f) (hx : graphAt f X F) :
    isSubset F Q := by
  obtain ⟨_,_,_,_,_,hs⟩ := h.2 X F hx
  exact fun A ha => ((hs A).mp ha).1

private theorem filterRun.grows (h : filterRun Q R B f) (hx : graphAt f X F)
    (hy : graphAt f Y G) (hxy : graphAt R X Y) : isSubset F G := by
  obtain ⟨D,g,hd,hg,hgf,hs⟩ := h.2 Y G hy
  obtain ⟨F',he,_⟩ := hg.entry ((hd X).mpr hxy)
  obtain rfl := h.1.single hx (he.mono hgf)
  exact fun A ha => hs.incl (h.sub hx A ha) (.inr ⟨X,F,he,ha⟩)

private theorem filterRun.accumulated (h : filterRun Q R B f)
    (hq : powerSet Q Ω) (hr : groundWellOrder Q R) (hb : groundFilterBasis Ω B)
    (hgf : isSubset g f)
    (hg : ∀ X F, graphAt g X F → groundFilterBasis Ω F) :
    groundBasis Ω (groundAccumulated B g) := by
  have start {X F : M} (hx : graphAt g X F) : isSubset B F := by
    obtain ⟨_,_,_,_,_,hs⟩ := h.2 X F (hx.mono hgf)
    exact fun A ha => hs.incl ((hq A).mpr (hb.typed A ha)) (.inl ha)
  obtain ⟨A,ha⟩ := hb.inhabited
  refine ⟨⟨A,.inl ha⟩,?_,?_,?_⟩
  · rintro D (hd|⟨X,F,hx,hd⟩)
    · exact hb.typed D hd
    · exact (hg X F hx).typed D hd
  · rintro D (hd|⟨X,F,hx,hd⟩)
    · exact hb.proper D hd
    · exact (hg X F hx).proper D hd
  · intro D E hd he
    have inside {X F : M} (hx : graphAt g X F) (hd : belongs D F) (he : belongs E F) :
        ∃ W, groundAccumulated B g W ∧ isSubset W D ∧ isSubset W E := by
      obtain ⟨W,hw,hwd,hwe⟩ := (hg X F hx).refine D E hd he
      exact ⟨W,.inr ⟨X,F,hx,hw⟩,hwd,hwe⟩
    rcases hd with hd|⟨X,F,hx,hd⟩ <;> rcases he with he|⟨Y,G,hy,he⟩
    · obtain ⟨W,hw,hwd,hwe⟩ := hb.refine D E hd he
      exact ⟨W,.inl hw,hwd,hwe⟩
    · exact inside hy (start hy D hd) he
    · exact inside hx hd (start hx E he)
    · have hx' := hx.mono hgf
      have hy' := hy.mono hgf
      rcases hr.total (h.1.domain hx') (h.1.domain hy') with rfl|hxy|hyx
      · exact inside hx hd ((h.1.single hy' hx') ▸ he)
      · exact inside hy (h.grows hx' hy' hxy D hd) he
      · exact inside hx hd (h.grows hy' hx' hyx E he)

private theorem filterRun.valid (h : filterRun Q R B f)
    (hq : powerSet Q Ω) (hr : groundWellOrder Q R) (hb : groundFilterBasis Ω B)
    (X F : M) (hx : graphAt f X F) : groundFilterBasis Ω F := by
  obtain ⟨D,hd⟩ := ground_separate Q
    (exQ (graphAtF 0 2 3 ⊓ notQ (groundFilterBasisF 1 3))) ![f,Ω]
  have he (X : M) : belongs X D ↔ belongs X Q ∧
      ∃ G, graphAt f X G ∧ ¬ groundFilterBasis Ω G := by
    simp only [hd,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_not,realize_graphAt,realize_groundFilterBasis]
    rfl
  by_contra hn
  obtain ⟨Y,hy,hmin⟩ := hr.minimal (D := D) (fun y e => ((he y).mp e).1)
    ⟨X,(he X).mpr ⟨h.1.domain hx,F,hx,hn⟩⟩
  obtain ⟨_,G,hyg,hbad⟩ := (he Y).mp hy
  obtain ⟨E,g,he',hg,hgf,hs⟩ := h.2 Y G hyg
  apply hbad
  apply hs.basis hq
  apply h.accumulated hq hr hb hgf
  intro A W ha
  by_contra hn'
  exact hmin A ((he' A).mp (hg.domain ha))
    ((he A).mpr ⟨h.1.domain (ha.mono hgf),W,ha.mono hgf,hn'⟩)

/-- Every proper directed basis in M extends to an ultrafilter of M.
The choices range over the entire power set computed by M. -/
theorem groundFilterBasis.extend (hb : groundFilterBasis Ω B) :
    ∃ U, ultrafilterOn Ω U ∧ isSubset B U := by
  obtain ⟨Q,hq⟩ := ground_powerset Ω
  obtain ⟨R,hr⟩ := ground_wellOrder Q
  obtain ⟨f,hf⟩ := filterRun.exists_run hr B
  have hall := hf.valid hq hr hb
  have ha := hf.accumulated hq hr hb (g := f) (fun _ => id) hall
  obtain ⟨U,hu⟩ := ground_separate Q (groundAccumulatedF 0 1 2) ![B,f]
  simp only [realize_groundAccumulated] at hu
  have he (X : M) : belongs X U ↔ groundAccumulated B f X :=
    (hu X).trans ⟨And.right,fun h => ⟨(hq X).mpr (ha.typed X h),h⟩⟩
  have hdec (X : M) (hx : isSubset X Ω) :
      ∃ Y, (∀ s, belongs s Y ↔ belongs s Ω ∧ ¬ belongs s X) ∧
        (belongs X U ∨ belongs Y U) := by
    obtain ⟨Y,hy⟩ := ground_separate Ω (notQ (belongsF 1 0)) ![X]
    simp only [notQ,BoundedFormula.realize_not,realize_belongs] at hy
    have hx' := (hq X).mpr hx
    obtain ⟨F,hF,_⟩ := hf.1.entry hx'
    obtain ⟨D,g,_,_,hgf,hs⟩ := hf.2 X F hF
    have hacc := hf.accumulated hq hr hb hgf (fun j G hj => hall j G (hj.mono hgf))
    have sub : isSubset F U := fun A hA => (he A).mpr (.inr ⟨X,F,hF,hA⟩)
    exact ⟨Y,hy,(hs.decide hq hacc hx' (Y := Y) hy).imp (sub X) (sub Y)⟩
  have hup (X Y : M) (hx : belongs X U) (hxy : isSubset X Y) (hy : isSubset Y Ω) :
      belongs Y U := by
    obtain ⟨Z,hz,hy'|hz'⟩ := hdec Y hy
    · exact hy'
    obtain ⟨W,hw,hwx,hwz⟩ := ha.refine X Z ((he X).mp hx) ((he Z).mp hz')
    obtain ⟨s,hs⟩ := ha.proper W hw
    exact (((hz s).mp (hwz s hs)).2 (hxy s (hwx s hs))).elim
  refine ⟨U,⟨fun X hx => ha.typed X ((he X).mp hx),?_,?_,hup,?_,hdec⟩,
    fun X hx => (he X).mpr (.inl hx)⟩
  · obtain ⟨X,hx⟩ := ha.inhabited
    exact hup X Ω ((he X).mpr hx) (ha.typed X hx) (fun _ => id)
  · intro X hex hx
    obtain ⟨s,hs⟩ := ha.proper X ((he X).mp hx)
    exact hex s hs
  · intro X Y hx hy
    obtain ⟨W,hw,hwx,hwy⟩ := ha.refine X Y ((he X).mp hx) ((he Y).mp hy)
    obtain ⟨Z,hz⟩ := ground_separate X (belongsF 1 0) ![Y]
    simp only [realize_belongs] at hz
    have hz' : intersectionSet Z X Y := hz
    exact ⟨Z,hup W Z ((he W).mpr hw)
      (fun s hs => (hz' s).mpr ⟨hwx s hs,hwy s hs⟩)
      (fun s hs => ha.typed X ((he X).mp hx) s ((hz' s).mp hs).1),hz'⟩

theorem groundFilterBasis.extend_free (hb : groundFilterBasis Ω B)
    (h : ∀ s, belongs s Ω → ∃ A, belongs A B ∧ ¬ belongs s A) :
    ∃ U, freeOn Ω U ∧ isSubset B U := by
  obtain ⟨U,hu,hsub⟩ := hb.extend
  refine ⟨U,⟨hu,?_⟩,hsub⟩
  intro s X hs hx
  obtain ⟨A,ha,hn⟩ := h s (hu.typed X hx s ((hs s).mpr rfl))
  obtain ⟨Y,hy,he⟩ := hu.intersection X A hx (hsub A ha)
  apply hu.proper Y _ hy
  intro z hz
  obtain ⟨hzx,hza⟩ := (he z).mp hz
  exact hn ((hs z).mp hzx ▸ hza)

end Michael.Internal
