module
public import Michael.Article.CodedIteration

/-! # Properness of one Boolean name for an order

The parameter is just an iterand over a complete Boolean algebra.
Elements are total names. Auxiliary sets are read by intersecting
them with the carrier. A countable set of names represents a name
for a countable set by taking their values, allowing repetitions.
The master inequality is predensity of the trace in Boolean values.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open scoped Classical
noncomputable section
namespace Michael.Article.Named

variable {A : Type} [CompleteBooleanAlgebra A] (Q : Iterand A)

abbrev Ops := ℕ → List Q.Coord → List (BVSet.{0,0} A) → Q.Coord

def Closed (F : Ops Q) (M : Set Q.Coord) (E : Set (BVSet.{0,0} A)) : Prop :=
  ∀ n l d, (∀ p ∈ l, p ∈ M) → (∀ D ∈ d, D ∈ E) → F n l d ∈ M

def Dense (D : BVSet.{0,0} A) : Prop :=
  ∀ z : Q.Coord, (⨆ v : Q.Coord, (decode v ∈ᴮ D) ⊓ Q.compare v z) = ⊤

def Master (M : Set Q.Coord) (E : Set (BVSet.{0,0} A)) (x : Q.Coord) : Prop :=
  ∀ D ∈ E, Dense Q D → ∀ z, Q.compare z x ≤
    ⨆ v : M, (decode v.val ∈ᴮ D) ⊓ Q.common z v.val

def ProperName : Prop :=
  ∃ F : Ops Q, ∀ (M : Set Q.Coord) (E : Set (BVSet.{0,0} A)),
    M.Countable → E.Countable → Closed Q F M E →
    ∀ a ∈ M, ∃ x, Q.compare x a = ⊤ ∧ Master Q M E x

theorem selector (D : BVSet.{0,0} A) :
    ∃ x : Q.Coord, ∀ y : Q.Coord, (decode y ∈ᴮ D) ≤ (decode x ∈ᴮ D) := by
  let f := fun t : BVSet.{0,0} A => (t ∈ᴮ Q.carrier) ⊓ (t ∈ᴮ D)
  have hf : Extensional f := by
    intro r s
    exact le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      (mem_congr_left r s Q.carrier))
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (mem_congr_left r s D))
  obtain ⟨t,ht⟩ := exists_maximum_of_extensional _ hf
  obtain ⟨x,_,hx,_⟩ := normalize_coordinate (p := f t) (x := t) (show f t ≤ _ from inf_le_left) Q.top_mem
  refine ⟨x,fun y => ?_⟩
  have h : (decode y ∈ᴮ D) ≤ f t := by
    refine le_trans ?_ ht.ge
    exact le_iSup_of_le (decode y) (le_inf (le_top.trans_eq y.property.symm) le_rfl)
  exact h.trans ((subst_iff hx (extensional_mem_left D)).mpr inf_le_right)

def pick (D : BVSet.{0,0} A) := (selector Q D).choose

end Michael.Article.Named
end
