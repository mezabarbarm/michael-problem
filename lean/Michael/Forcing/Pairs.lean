module

public import Michael.Forcing.Statement
import all BooleanValuedAnalysis.SetTheory.ZF.BasicAxioms

/-!
# Ordered pairs in the membership language and in Boolean quotients

The representation is Kuratowski's. Boolean equality of pairs reduces
to the meet of the two component equalities by prime separation.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M]

/-- Extensionality in an arbitrary model of the object theory. -/
theorem extensionality [h : M ⊨ ZFC.theory] {x y : M}
    (he : ∀ z : M, belongs z x ↔ belongs z y) : x = y := by
  have hx := h.realize_of_mem ZF.extensionality (ZFC.IsAxiom.zf .extensionality)
  change (allQ (allQ (impQ (allQ (iffQ
    (belongsF (Fin.last 2) (Fin.last 0).castSucc.castSucc)
    (belongsF (Fin.last 2) (Fin.last 1).castSucc)))
    (sameF (Fin.last 0).castSucc (Fin.last 1))))).Realize
    (default : Empty → M) (default : Fin 0 → M) at hx
  simp only [allQ, impQ, iffQ, _root_.FirstOrder.Language.BoundedFormula.realize_all,
    _root_.FirstOrder.Language.BoundedFormula.realize_imp,
    _root_.FirstOrder.Language.BoundedFormula.realize_iff, realize_belongs, realize_same,
    Fin.snoc_last, Fin.snoc_castSucc] at hx
  exact hx x y he

theorem pairCode.unique [M ⊨ ZFC.theory] {p q x y : M}
    (hp : pairCode p x y) (hq : pairCode q x y) : p = q :=
  extensionality fun z => (hp z).trans (hq z).symm

theorem doubleton_exists [h : M ⊨ ZFC.theory] (x y : M) : ∃ p, doubleton p x y := by
  have hx := h.realize_of_mem ZF.pairing (ZFC.IsAxiom.zf .pairing)
  change (allQ (allQ (exQ (doubletonF (Fin.last 2)
    (Fin.last 0).castSucc.castSucc (Fin.last 1).castSucc)))).Realize
    (default : Empty → M) (default : Fin 0 → M) at hx
  simp only [allQ, exQ, _root_.FirstOrder.Language.BoundedFormula.realize_all,
    _root_.FirstOrder.Language.BoundedFormula.realize_ex, realize_doubleton,
    Fin.snoc_last, Fin.snoc_castSucc] at hx
  exact hx x y

theorem singleton_iff {A x : M} : singletonSet A x ↔ doubleton A x x := by
  simp only [singletonSet, doubleton, or_self]

theorem pairCode_of_doubleton [M ⊨ ZFC.theory] {p s d x y : M}
    (hp : doubleton p s d) (hs : doubleton s x x) (hd : doubleton d x y) :
    pairCode p x y := by
  intro z
  rw [hp z, singleton_iff]
  exact or_congr
    ⟨fun h => h.symm ▸ hs, fun hz => extensionality fun t => (hz t).trans (hs t).symm⟩
    ⟨fun h => h.symm ▸ hd, fun hz => extensionality fun t => (hz t).trans (hd t).symm⟩

theorem pairCode_exists [M ⊨ ZFC.theory] (x y : M) : ∃ p, pairCode p x y := by
  obtain ⟨s, hs⟩ := doubleton_exists x x
  obtain ⟨d, hd⟩ := doubleton_exists x y
  obtain ⟨p, hp⟩ := doubleton_exists s d
  exact ⟨p, pairCode_of_doubleton hp hs hd⟩

private theorem pairCode.second [M ⊨ ZFC.theory] {p x y z : M}
    (h : pairCode p x y) (h' : pairCode p x z) : y = x ∨ y = z := by
  obtain ⟨d, hd⟩ := doubleton_exists x y
  have hy := (hd y).mpr (.inr rfl)
  rcases (h' d).mp ((h d).mpr (.inr hd)) with hs | hd'
  · exact .inl ((hs y).mp hy)
  · exact (hd' y).mp hy

theorem pairCode.inj [M ⊨ ZFC.theory] {p x y x' y' : M}
    (h : pairCode p x y) (h' : pairCode p x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, hs⟩ := doubleton_exists x x
  have hs' := singleton_iff.mpr hs
  have hx : belongs x' s := by
    rcases (h' s).mp ((h s).mpr (.inl hs')) with hu | hd
    · exact (hu x').mpr rfl
    · exact (hd x').mpr (.inl rfl)
  have he := (hs' x').mp hx
  subst x'
  refine ⟨rfl, ?_⟩
  rcases h.second h' with e | e
  · exact (h'.second h).elim (fun e' => e.trans e'.symm) Eq.symm
  · exact e

theorem graphAt_iff [M ⊨ ZFC.theory] {p x y : M} (hp : pairCode p x y) (f : M) :
    graphAt f x y ↔ belongs p f := by
  constructor
  · rintro ⟨q, hq, eq⟩
    rwa [hp.unique eq]
  · exact fun h => ⟨p, h, hp⟩

end Michael.Internal

namespace Michael.Forcing

open Michael.Internal

universe u

variable {𝔹 : Type u} [CompleteBooleanAlgebra 𝔹] (I : Order.Ideal 𝔹) [hi : I.IsPrime]

include hi in
theorem accepted_inf {a b : 𝔹} : a ⊓ b ∉ I ↔ a ∉ I ∧ b ∉ I :=
  ⟨fun h => ⟨fun ha => h (I.lower inf_le_left ha), fun hb => h (I.lower inf_le_right hb)⟩,
   fun h => accepted_meet I h.1 h.2⟩

omit hi in
theorem accepted_sup {a b : 𝔹} : a ⊔ b ∉ I ↔ a ∉ I ∨ b ∉ I := by
  constructor
  · intro h
    by_cases ha : a ∈ I
    · exact .inr (fun hb => h (Order.Ideal.sup_mem ha hb))
    · exact .inl ha
  · rintro (h | h) he
    · exact h (I.lower le_sup_left he)
    · exact h (I.lower le_sup_right he)

theorem belongs_quotientName (x y : BVSet.{u,u} 𝔹) :
    belongs (quotientName I x) (quotientName I y) ↔ (x ∈ᴮ y) ∉ I := Iff.rfl

theorem doubleton_quotient (x y : BVSet.{u,u} 𝔹) :
    doubleton (quotientName I (BVSet.pair x y)) (quotientName I x) (quotientName I y) := by
  intro z
  obtain ⟨z, rfl⟩ := quotientName_surjective I z
  rw [belongs_quotientName, BVSet.mem_pair, accepted_sup, quotientName_eq, quotientName_eq]

def ordered (x y : BVSet.{u,u} 𝔹) := BVSet.pair (BVSet.pair x x) (BVSet.pair x y)

theorem ordered_quotient (x y : BVSet.{u,u} 𝔹) :
    pairCode (quotientName I (ordered x y)) (quotientName I x) (quotientName I y) :=
  pairCode_of_doubleton (doubleton_quotient I _ _) (doubleton_quotient I x x)
    (doubleton_quotient I x y)

theorem ordered_eq_iff (x y a b : BVSet.{u,u} 𝔹) :
    (ordered x y =ᴮ ordered a b) ∉ I ↔ ((x =ᴮ a) ⊓ (y =ᴮ b)) ∉ I := by
  rw [accepted_inf, ← quotientName_eq, ← quotientName_eq, ← quotientName_eq]
  constructor
  · intro h
    have hx := ordered_quotient I x y
    rw [h] at hx
    exact hx.inj (ordered_quotient I a b)
  · rintro ⟨h₁, h₂⟩
    have hx := ordered_quotient I x y
    rw [h₁, h₂] at hx
    exact hx.unique (ordered_quotient I a b)

theorem bvEq_ordered (x y a b : BVSet.{u,u} 𝔹) :
    (ordered x y =ᴮ ordered a b) = (x =ᴮ a) ⊓ (y =ᴮ b) := by
  apply le_antisymm
  · exact (forces_iff_prime _ _).mpr fun J _ => (ordered_eq_iff J x y a b).mp
  · exact (forces_iff_prime _ _).mpr fun J _ => (ordered_eq_iff J x y a b).mpr

/-- Two-element pre-set with the same index type as the Boolean pair. -/
def groundPair (x y : PSet.{u}) : PSet.{u} :=
  PSet.mk (ULift.{u} Bool) (fun i => if i.down then y else x)

def groundOrdered (x y : PSet.{u}) := groundPair (groundPair x x) (groundPair x y)

theorem check_groundPair (x y : PSet.{u}) :
    check (𝔹 := 𝔹) (groundPair x y) = BVSet.pair (check x) (check y) := by
  unfold groundPair BVSet.pair
  rw [check_mk]
  congr 1
  funext i
  split <;> rfl

theorem check_groundOrdered (x y : PSet.{u}) :
    check (𝔹 := 𝔹) (groundOrdered x y) = ordered (check x) (check y) := by
  simp only [groundOrdered, check_groundPair, ordered]

end Michael.Forcing
