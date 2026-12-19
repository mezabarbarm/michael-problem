module
public import Michael.Article.Tables

/-! # Functions of two sorts in Boolean-valued semantics

An argument carries both an ordinal name and a Baire name. Ignoring
one coordinate gives either sort separately. Locality is substitution
of equals under a Boolean condition. A function number can specify any
finite arity. An arbitrary default extends it to all other lengths.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Cardinal Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open Michael.First (DigitName)
open scoped Classical
noncomputable section
namespace Michael.Article.IterationFacts
variable {S : System.{0,0} Kappa}

variable {T : Type} {C : Type} [CompleteBooleanAlgebra C]

def Same (b : C) (x y : OutputName T C) : Prop :=
  (∀ i, b ⊓ x.ord i = b ⊓ y.ord i) ∧
  ∀ i n, b ⊓ x.real.val i n = b ⊓ y.real.val i n

def Local (H : ℕ → List (OutputName T C) → OutputName T C) : Prop :=
  ∀ l b x y, List.Forall₂ (Same b) x y → Same b (H l x) (H l y)

theorem Same.weaken {b c : C} {x y : OutputName T C} (h : Same b x y) (hc : c ≤ b) :
    Same c x y := by
  have e {u v : C} (he : b ⊓ u = b ⊓ v) : c ⊓ u = c ⊓ v := by
    calc
      c ⊓ u = (c ⊓ b) ⊓ u := by rw [inf_eq_left.mpr hc]
      _ = c ⊓ v := by rw [inf_assoc,he,← inf_assoc,inf_eq_left.mpr hc]
  exact ⟨fun i => e (h.1 i),fun i n => e (h.2 i n)⟩

def constPair (a : T) (x : DigitName C) : OutputName T C :=
  ⟨fun t => if a = t then ⊤ else ⊥,by
    constructor
    · exact top_unique (le_iSup_of_le a (by simp))
    · intro i j h
      by_cases e : a = i
      · subst i
        simp [h]
      simp [e],x⟩

abbrev Final (S : System.{0,0} Kappa) := OutputName Kappa (Algebra S)
abbrev Before (S : System.{0,0} Kappa) (δ : Kappa) := OutputName (Iio δ) (At S δ)

def extendName (δ : Kappa) (x : Before S δ) : Final S :=
  ⟨_,(x.total.hom (emb S δ)).map Subtype.val,mapDigits (emb S δ) x.real⟩

theorem extend_inside (δ : Kappa) (x : Before S δ) (i : Iio δ) :
    (extendName δ x).ord i.val = emb S δ (x.ord i) := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_of_eq (congrArg (fun t => emb S δ (x.ord t)) (Subtype.ext hj))
  · exact le_iSup_of_le i (le_iSup_of_le rfl le_rfl)

theorem extend_outside (δ : Kappa) (x : Before S δ) (i : Kappa) (h : ¬i < δ) :
    (extendName δ x).ord i = ⊥ := by
  apply bot_unique
  exact iSup_le fun j => iSup_le fun he => (h (he ▸ j.property)).elim

theorem agrees_eq {δ : Kappa} {x : Final S} {y : Before S δ} (h : Agrees δ x y) :
    extendName δ y = x := by
  have e : (extendName δ y).ord = x.ord := by
    funext i
    by_cases hi : i < δ
    · exact (extend_inside _ _ ⟨i,hi⟩).trans (h.2.1 _)
    rw [extend_outside δ _ i hi]
    exact (not_not.mp (mt (h.1 i) hi)).symm
  have g : (extendName δ y).real = x.real := h.2.2
  generalize extendName δ y = z at *
  cases x
  cases z
  simp only [OutputName.mk.injEq]
  exact ⟨e,g⟩

theorem extend_agrees {δ : Kappa} (x : Before S δ) : Agrees δ (extendName δ x) x :=
  ⟨fun i h => of_not_not fun hi => h (extend_outside _ _ _ hi),
    fun i => (extend_inside _ _ i).symm,rfl⟩

theorem same_extend {δ : Kappa} (b : At S δ) (x y : Before S δ) :
    Same (emb S δ b) (extendName δ x) (extendName δ y) ↔ Same b x y := by
  have inj : Function.Injective (emb S δ) := (projection S _).embedding_injective
  constructor
  · intro h
    constructor
    · intro i
      apply inj
      rw [map_inf,map_inf,← extend_inside,← extend_inside]
      exact h.1 _
    · intro i n
      apply inj
      rw [map_inf,map_inf]
      exact h.2 i n
  · intro h
    constructor
    · intro i
      by_cases hi : i < δ
      · rw [extend_inside δ x ⟨i,hi⟩,extend_inside δ y ⟨i,hi⟩,← map_inf,← map_inf,h.1]
      rw [extend_outside δ x i hi,extend_outside δ y i hi]
    · intro i n
      exact (map_inf _ _ _).symm.trans ((congrArg (emb S δ) (h.2 i n)).trans (map_inf _ _ _))

def decodeArgs (f : Catalogue S) : List (Kappa × OmegaOne) → List (Final S)
  | a::b::l => constPair a.1 (mapDigits (emb S b.1) (f b.1 b.2)) :: decodeArgs f l
  | _ => []

theorem liftCode_eq (f : Catalogue S) (δ : Kappa) (u : Iio δ × OmegaOne) :
    mapDigits (emb S δ) (liftCode f δ u) =
      mapDigits (emb S u.1.val) (f u.1.val u.2) :=
  Subtype.ext (funext fun _ => funext fun _ => embedding_coherent _ _ _ _)

end Michael.Article.IterationFacts
end
