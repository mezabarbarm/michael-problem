module

public import Michael.Forcing.GroundModelOmega
public import Michael.Forcing.GroundModelOrdinals

/-!
# The natural numbers of an arbitrary ground model

All inductions in this file use formulas with parameters and Separation
inside the given model. No external standardness assumption is used.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w x y z : M} {n : ℕ}

theorem ground_ordinal_induction (φ : Code (n+1)) (v : Fin n → M)
    (h : ∀ x, ordinalSet x → (∀ y, belongs y x → φ.Realize default (Fin.snoc v y)) →
      φ.Realize default (Fin.snoc v x)) :
    ∀ x, ordinalSet x → φ.Realize default (Fin.snoc v x) := by
  intro x hx
  apply h x hx
  intro y hy
  by_contra hn
  obtain ⟨D,hD⟩ := ground_separate x φ.not v
  simp only [BoundedFormula.realize_not] at hD
  obtain ⟨a,ha,hmin⟩ := ground_minimal
    (show ∃ a, belongs a D from ⟨y,(hD y).mpr ⟨hy,hn⟩⟩)
  obtain ⟨hax,hna⟩ := (hD a).mp ha
  apply hna
  apply h a (hx.member hax)
  intro b hb
  by_contra hnb
  exact hmin b hb ((hD b).mpr ⟨hx.1 a hax b hb,hnb⟩)

def groundOrdinalComparable (x y : M) : Prop := belongs x y ∨ x = y ∨ belongs y x

def groundOrdinalComparableF (x y : Fin n) : Code n :=
  belongsF x y ⊔ (sameF x y ⊔ belongsF y x)

theorem realize_groundOrdinalComparable (x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundOrdinalComparableF x y).Realize a v ↔ groundOrdinalComparable (v x) (v y) := by
  simp only [groundOrdinalComparableF,groundOrdinalComparable,BoundedFormula.realize_sup,
    realize_belongs,realize_same]

theorem ground_ordinal_compare (hx : ordinalSet x) (hy : ordinalSet y) :
    belongs x y ∨ x = y ∨ belongs y x := by
  have step (x : M) (hx : ordinalSet x)
      (ih : ∀ a, belongs a x → ∀ y, ordinalSet y → groundOrdinalComparable a y) :
      ∀ y, ordinalSet y → groundOrdinalComparable x y := by
    have h := ground_ordinal_induction (groundOrdinalComparableF 0 1) ![x]
    simp only [realize_groundOrdinalComparable] at h
    apply h
    intro y hy ih'
    change ∀ a, belongs a y → groundOrdinalComparable x a at ih'
    change groundOrdinalComparable x y
    by_cases hxy : belongs x y
    · exact .inl hxy
    by_cases hyx : belongs y x
    · exact .inr (.inr hyx)
    refine .inr (.inl (extensionality fun a => ⟨fun ha => ?_,fun ha => ?_⟩))
    · rcases ih a ha y hy with h | rfl | h
      · exact h
      · exact (hyx ha).elim
      · exact (hyx (hx.1 a ha y h)).elim
    · rcases ih' a ha with h | rfl | h
      · exact (hxy (hy.1 a ha x h)).elim
      · exact (hxy ha).elim
      · exact h
  have h := ground_ordinal_induction (n := 0)
    (allQ (impQ (ordinalSetF 1) (groundOrdinalComparableF 0 1))) (default : Fin 0 → M)
  simp only [allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_ordinalSet,realize_groundOrdinalComparable] at h
  exact h step x hx y hy

theorem ground_successor (x : M) : ∃ y, isSuccessor x y := by
  obtain ⟨S,hS⟩ := doubleton_exists x x
  obtain ⟨y,hy⟩ := ground_union₂ x S
  refine ⟨y,fun z => ?_⟩
  exact (hy z).trans (or_congr_right ((hS z).trans ⟨fun h => h.elim id id,Or.inl⟩))

theorem isSuccessor.transitive (hx : transitiveSet x) (hs : isSuccessor x y) :
    transitiveSet y := by
  intro a ha b hb
  apply (hs b).mpr
  rcases (hs a).mp ha with ha | rfl
  · exact .inl (hx a ha b hb)
  · exact .inl hb

theorem isSuccessor.ordinal (hx : ordinalSet x) (hs : isSuccessor x y) :
    ordinalSet y := by
  refine ⟨hs.transitive hx.1,?_⟩
  intro a ha
  rcases (hs a).mp ha with ha | rfl
  · exact hx.2 a ha
  · exact hx.1

theorem omegaSet.transitive (hw : omegaSet w) : transitiveSet w := by
  have h := ground_omega_induction hw (isSubsetF 1 0) ![w]
  simp only [realize_isSubset] at h
  change ∀ x, belongs x w → isSubset x w
  apply h
  · intro x hx z hz
    exact (hx z hz).elim
  · intro x hx ih y hy z hz
    rcases (hy z).mp hz with hz | rfl
    · exact ih z hz
    · exact hx

theorem omegaSet.ordinal (hw : omegaSet w) : ordinalSet w := by
  refine ⟨hw.transitive,?_⟩
  have h := ground_omega_induction (n := 0) hw (transitiveSetF 0) default
  simp only [realize_transitiveSet] at h
  exact h (fun x hx y hy => (hx y hy).elim)
    (fun _ _ ih _ hs => hs.transitive ih)

theorem omegaSet.member_ordinal (hw : omegaSet w) (hx : belongs x w) : ordinalSet x :=
  hw.ordinal.member hx

theorem omegaSet.zero_or_successor (hw : omegaSet w) (hx : belongs x w) :
    isEmptySet x ∨ ∃ y, belongs y w ∧ isSuccessor y x := by
  have h := ground_omega_induction hw
    (isEmptySetF 1 ⊔ exQ (belongsF 2 0 ⊓ isSuccessorF 2 1)) ![w]
  simp only [BoundedFormula.realize_sup,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_isEmptySet,realize_belongs,
    realize_isSuccessor] at h
  exact h (fun _ he => .inl he) (fun y hy _ z hz => .inr ⟨y,hy,hz⟩) x hx

theorem isSuccessor.injective (hx : ordinalSet x) (hy : ordinalSet y)
    (hxz : isSuccessor x z) (hyz : isSuccessor y z) : x = y := by
  have hxy := (hyz x).mp ((hxz x).mpr (.inr rfl))
  have hyx := (hxz y).mp ((hyz y).mpr (.inr rfl))
  rcases hxy with hxy | hxy
  · rcases hyx with hyx | hyx
    · exact (ground_not_self x (hx.1 y hyx x hxy)).elim
    · exact hyx.symm
  · exact hxy

end Michael.Internal
