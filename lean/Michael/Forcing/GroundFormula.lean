module

public import Michael.Forcing.GroundAtoms

/-!
# The forcing translation in the ground language

The recursion is on a fixed external formula. Both the names and the
extensions of a condition range over elements of the ground structure.
The atomic cases use internal sets witnessing the local table equations.
The translation makes no assumption of external well-foundedness.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n m : ℕ}

/-- In the pure membership language every term of a formula without
free variables is one of the variables in scope. -/
def groundVariable : BooleanValued.SetTheory.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inr i) => i
  | .var (.inl e) => nomatch e
  | .func f _ => nomatch f

/-- Forcing of a fixed external formula, defined by recursion on its syntax.
The intended arguments in the assignment are names. A condition must
be a member of P even in the case of a vacuous implication. -/
def groundForces (P R : M) : ∀ {n : ℕ}, Code n → M → (Fin n → M) → Prop
  | _, .falsum, _, _ => False
  | _, .equal x y, p, v => groundForceEq P R p (v (groundVariable x)) (v (groundVariable y))
  | _, .rel Relation.mem ts, p, v =>
      groundForceMem P R p (v (groundVariable (ts 0))) (v (groundVariable (ts 1)))
  | _, .imp φ ψ, p, v => belongs p P ∧ ∀ q, belongs q P → graphAt R q p →
      groundForces P R φ q v → groundForces P R ψ q v
  | _, .all φ, p, v => belongs p P ∧ ∀ x, groundName P x →
      groundForces P R φ p (Fin.snoc v x)

/-- A first-order formula in the original language. The assignment b maps
the variables of the forced formula to variables in the ground formula.
An implication introduces a fresh condition. A universal quantifier
introduces a fresh name. -/
def groundForcesF : ∀ {n : ℕ}, Code n → ∀ {m : ℕ},
    Fin m → Fin m → Fin m → (Fin n → Fin m) → Code m
  | _, .falsum, _, _, _, _, _ => .falsum
  | _, .equal x y, _, P, R, p, b =>
      groundForceEqF P R p (b (groundVariable x)) (b (groundVariable y))
  | _, .rel Relation.mem ts, _, P, R, p, b =>
      groundForceMemF P R p (b (groundVariable (ts 0))) (b (groundVariable (ts 1)))
  | _, .imp φ ψ, m, P, R, p, b =>
      belongsF p P ⊓ allQ (impQ (belongsF (Fin.last m) P.castSucc)
        (impQ (graphAtF R.castSucc (Fin.last m) p.castSucc)
          (impQ (groundForcesF φ P.castSucc R.castSucc (Fin.last m) (Fin.castSucc ∘ b))
            (groundForcesF ψ P.castSucc R.castSucc (Fin.last m) (Fin.castSucc ∘ b)))))
  | _, .all φ, m, P, R, p, b =>
      belongsF p P ⊓ allQ (impQ (groundNameF P.castSucc (Fin.last m))
        (groundForcesF φ P.castSucc R.castSucc p.castSucc
          (Fin.snoc (Fin.castSucc ∘ b) (Fin.last m))))

private theorem snoc_comp_cast {α : Type u} (v : Fin m → α) (x : α) (b : Fin n → Fin m) :
    Fin.snoc v x ∘ (Fin.castSucc ∘ b) = v ∘ b := by
  funext i
  simp only [Function.comp_apply, Fin.snoc_castSucc]

theorem realize_groundForces (φ : Code n) (P R p : Fin m) (b : Fin n → Fin m)
    (a : Empty → M) (v : Fin m → M) :
    (groundForcesF φ P R p b).Realize a v ↔ groundForces (v P) (v R) φ (v p) (v ∘ b) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal x y => exact realize_groundForceEq _ _ _ _ _ a v
  | rel r ts =>
      cases r
      exact realize_groundForceMem _ _ _ _ _ a v
  | imp φ ψ ihφ ihψ =>
      simp only [groundForcesF, groundForces, allQ, impQ, BoundedFormula.realize_inf,
        BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs, realize_graphAt,
        ihφ, ihψ, Fin.snoc_last, Fin.snoc_castSucc, snoc_comp_cast]
  | all φ ih =>
      simp only [groundForcesF, groundForces, allQ, impQ, BoundedFormula.realize_inf,
        BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_belongs, realize_groundName,
        ih, Fin.comp_snoc, Fin.snoc_last, Fin.snoc_castSucc, snoc_comp_cast]

variable {P R p q : M} {φ : Code n} {v : Fin n → M}

theorem groundForces.strengthen (h : groundForces P R φ p v)
    (ho : preorderOn P R) (hq : graphAt R q p) : groundForces P R φ q v := by
  induction φ generalizing p q with
  | falsum => exact h
  | equal x y => exact groundForceEq.strengthen h ho hq
  | rel r ts =>
      cases r
      exact groundForceMem.strengthen h ho hq
  | imp φ ψ _ _ =>
      rw [groundForces] at h ⊢
      exact ⟨(ho.2.1 _ _ hq).1, fun r hr hrq => h.2 r hr (ho.2.2 r q p hrq hq)⟩
  | all φ ih =>
      rw [groundForces] at h ⊢
      exact ⟨(ho.2.1 _ _ hq).1, fun x hx => ih (h.2 x hx) hq⟩

theorem groundForces_not_iff :
    groundForces P R φ.not p v ↔
      belongs p P ∧ ∀ q, belongs q P → graphAt R q p → ¬ groundForces P R φ q v :=
  Iff.rfl

/-- The existential quantifier, encoded as ¬∀¬, gives dense witnesses.
No global choice of a single name is involved. -/
theorem groundForces_ex_iff {ψ : Code (n + 1)} :
    groundForces P R ψ.ex p v ↔ belongs p P ∧
      ∀ q, belongs q P → graphAt R q p →
        ∃ r, belongs r P ∧ graphAt R r q ∧
          ∃ x, groundName P x ∧ groundForces P R ψ r (Fin.snoc v x) := by
  rw [BoundedFormula.ex, groundForces_not_iff]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun q hq hqp => ?_⟩
    by_contra hn
    apply h q hq hqp
    rw [groundForces]
    refine ⟨hq, fun x hx => groundForces_not_iff.mpr ⟨hq, fun r hr hrq hf => ?_⟩⟩
    exact hn ⟨r,hr,hrq,x,hx,hf⟩
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun q hq hqp hn => ?_⟩
    obtain ⟨r,hr,hrq,x,hx,hf⟩ := h q hq hqp
    rw [groundForces] at hn
    exact (groundForces_not_iff.mp (hn.2 x hx)).2 r hr hrq hf

/-- Top condition t forces the Michael-space conclusion and preserves
each ground cardinal, with a checked name witnessed inside the model. -/
def groundConclusion (P R t : M) : Prop :=
  groundForces P R noMichaelF t default ∧
    ∀ κ, cardinalSet κ → ∃ y, checkedName P t κ y ∧
      groundForces P R (cardinalSetF (0 : Fin 1)) t (fun _ => y)

def groundConclusionF (P R t : Fin m) : Code m :=
  groundForcesF noMichaelF P R t default ⊓
    allQ (impQ (cardinalSetF (Fin.last m))
      (exQ (checkedNameF P.castSucc.castSucc t.castSucc.castSucc
        (Fin.last m).castSucc (Fin.last (m + 1)) ⊓
        groundForcesF (cardinalSetF (0 : Fin 1)) P.castSucc.castSucc
          R.castSucc.castSucc t.castSucc.castSucc (fun _ => Fin.last (m + 1)))))

theorem realize_groundConclusion (P R t : Fin m) (a : Empty → M) (v : Fin m → M) :
    (groundConclusionF P R t).Realize a v ↔ groundConclusion (v P) (v R) (v t) := by
  have h0 : v ∘ (default : Fin 0 → Fin m) = (default : Fin 0 → M) :=
    funext fun i => Fin.elim0 i
  simp only [groundConclusionF, groundConclusion, allQ, exQ, impQ,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, realize_cardinalSet, realize_checkedName, realize_groundForces,
    h0, Fin.snoc_last, Fin.snoc_castSucc]
  simp only [Function.comp_def, Fin.snoc_last]

/-- Internal forcing formulation. The existential witnesses for P, R
and t are elements of the prescribed structure. -/
def groundExtension (M : Type u) [language.Structure M] : Prop :=
  ∃ P R t : M, forcingOrder P R t ∧ groundConclusion P R t

def groundExtensionF : BooleanValued.SetTheory.Sentence :=
  exQ (exQ (exQ (forcingOrderF (0 : Fin 3) 1 2 ⊓ groundConclusionF (0 : Fin 3) 1 2)))

theorem realize_groundExtension (M : Type u) [language.Structure M] :
    (M ⊨ groundExtensionF) ↔ groundExtension M := by
  change (BoundedFormula.Realize groundExtensionF (default : Empty → M)
    (default : Fin 0 → M)) ↔ _
  let P := (Fin.last 0).castSucc.castSucc
  let R := (Fin.last 1).castSucc
  let t := Fin.last 2
  change (exQ (exQ (exQ (forcingOrderF P R t ⊓ groundConclusionF P R t)))).Realize _ _ ↔ _
  simp only [groundExtension, P, R, t, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_forcingOrder, realize_groundConclusion,
    Fin.snoc_last, Fin.snoc_castSucc]

end Michael.Internal
