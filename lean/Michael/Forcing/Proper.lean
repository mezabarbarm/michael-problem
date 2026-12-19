module

public import Michael.Forcing.External

/-!
# Master conditions for countable sets of parameters

The two sorts are conditions and subsets of the forcing order. A
countable collection of finitary operations specifies which countable
parameter sets are closed. The club lemmas justify using such closure
conditions in the definition of properness.
-/

@[expose] public section

namespace Michael.Forcing

universe u

variable {P : Type u} [Preorder P]

/-- Dense sets belonging to the second sort have a predense trace on the first. -/
def Master (M : Set P) (E : Set (Set P)) (p : P) : Prop :=
  ∀ D ∈ E, External.Dense D → Completion.PredenseBelow p (D ∩ M)

theorem Master.mono {M : Set P} {E : Set (Set P)} {p q : P} (h : Master M E p)
    (hq : q ≤ p) : Master M E q :=
  fun D hd hD r hr => h D hd hD r (hr.trans hq)

theorem Master.iff_boolean {M : Set P} {E : Set (Set P)} {p : P} :
    Master M E p ↔ ∀ D ∈ E, External.Dense D →
      Forces (Completion.value p) (sSup (Completion.value '' (D ∩ M))) := by
  simp only [Master, Forces, Completion.predenseBelow_iff]

/-- The operations can depend on any finite list of parameters of either sort. -/
abbrev SkolemOps (P : Type u) := ℕ → List P → List (Set P) → P

def SkolemClosed (F : SkolemOps P) (M : Set P) (E : Set (Set P)) : Prop :=
  ∀ n l d, (∀ p ∈ l, p ∈ M) → (∀ D ∈ d, D ∈ E) → F n l d ∈ M

/-- A single family of finitary operations works for every countable
closed pair and for every condition in the first sort. -/
def Proper (P : Type u) [Preorder P] : Prop :=
  ∃ F : SkolemOps P, ∀ M : Set P, ∀ E : Set (Set P), M.Countable → E.Countable →
    SkolemClosed F M E → ∀ p ∈ M, ∃ q ≤ p, Master M E q

end Michael.Forcing
