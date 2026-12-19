module

public import Michael.Forcing.GroundFormulaRelations

/-!
# Internal existence of the atomic forcing tables

Take all pairs of tables satisfying the forward implications, and
collect the entries occurring in some such pair. This is a definable
test on triples, so the resulting tables are internal. Monotonicity
makes the pair post-fixed. Applying the equations once more gives
another internal post-fixed pair, proving the converse inclusions by
maximality. This argument needs no external well-foundedness.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R U E N E' N' p x y : M}

/-- Only the forward implications of the atomic equations. -/
def postfixedTables (P R U E N : M) : Prop :=
  ∀ p, belongs p P → ∀ x, belongs x U → ∀ y, belongs y U →
    (atomLookup E p x y → eqEquation P R N p x y) ∧
    (atomLookup N p x y → memEquation P R E p x y)

def postfixedTablesF (P R U E N : Fin n) : Code n :=
  let p := (Fin.last n).castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc
  let y := Fin.last (n+2)
  let P' := P.castSucc.castSucc.castSucc
  let R' := R.castSucc.castSucc.castSucc
  let E' := E.castSucc.castSucc.castSucc
  let N' := N.castSucc.castSucc.castSucc
  allQ (impQ (belongsF (Fin.last n) P.castSucc)
    (allQ (impQ (belongsF (Fin.last (n+1)) U.castSucc.castSucc)
      (allQ (impQ (belongsF y U.castSucc.castSucc.castSucc)
        (impQ (atomLookupF E' p x y) (eqEquationF P' R' N' p x y) ⊓
         impQ (atomLookupF N' p x y) (memEquationF P' R' E' p x y)))))))

theorem realize_postfixedTables (P R U E N : Fin n) (a : Empty → M) (v : Fin n → M) :
    (postfixedTablesF P R U E N).Realize a v ↔ postfixedTables (v P) (v R) (v U) (v E) (v N) := by
  simp only [postfixedTablesF, postfixedTables, allQ, impQ, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_all, realize_eqEquation,
    realize_memEquation, realize_atomLookup, realize_belongs, Fin.snoc_last, Fin.snoc_castSucc]

/-- Select an entry of the union of the internal post-fixed pairs. -/
private def unionEntryF (eq : Bool) (P R U p x y : Fin n) : Code n :=
  let E := (Fin.last n).castSucc
  let N := Fin.last (n+1)
  exQ (exQ (postfixedTablesF P.castSucc.castSucc R.castSucc.castSucc U.castSucc.castSucc E N ⊓
    atomLookupF (if eq then E else N) p.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc))

private theorem realize_unionEntry (eq : Bool) (P R U p x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (unionEntryF eq P R U p x y).Realize a v ↔
      ∃ E N, postfixedTables (v P) (v R) (v U) E N ∧
        atomLookup (if eq then E else N) (v p) (v x) (v y) := by
  cases eq <;> simp only [unionEntryF, exQ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_postfixedTables, realize_atomLookup, Fin.snoc_last, Fin.snoc_castSucc,
    Bool.false_eq_true, ↓reduceIte]

variable [M ⊨ ZFC.theory]

/-- Three-parameter specialization used for both the union and the
one-step application of the recursion equations. -/
private theorem table₃ (P U A B C : M)
    (F : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Code 6)
    (f : M → M → M → M → M → M → Prop)
    (h : ∀ i j k p x y (a : Empty → M) (v : Fin 6 → M),
      (F i j k p x y).Realize a v ↔ f (v i) (v j) (v k) (v p) (v x) (v y)) :
    ∃ D, ∀ p, belongs p P → ∀ x, belongs x U → ∀ y, belongs y U →
      (atomLookup D p x y ↔ f A B C p x y) := by
  obtain ⟨D,hD⟩ := ground_table (n := 3) P U (F 0 1 2 3 4 5) ![A,B,C]
  refine ⟨D, fun p hp x hx y hy => (hD p hp x hx y hy).trans ?_⟩
  exact h 0 1 2 3 4 5 default _

/-- Inclusion only on the part of a table that is read by the equations. -/
private def tableLE (P U A B : M) : Prop :=
  ∀ p, belongs p P → ∀ x, belongs x U → ∀ y, belongs y U →
    atomLookup A p x y → atomLookup B p x y

private theorem memEquation.mono_table (hu : namePool U P) (hy : belongs y U)
    (hle : tableLE P U E E') (hx : belongs x U) (h : memEquation P R E p x y) :
    memEquation P R E' p x y := by
  intro q hq hqp
  obtain ⟨v,hv,hvq,s,hs,hvs,z,hz,he⟩ := h q hq hqp
  exact ⟨v,hv,hvq,s,hs,hvs,z,hz,hle v hv x hx z (hu.child_mem hy hz) he⟩

private theorem subEquation.mono_table (hu : namePool U P) (hy : belongs y U)
    (hle : tableLE P U N N') (hx : belongs x U) (h : subEquation P R N p x y) :
    subEquation P R N' p x y := by
  intro z s hs hz q hq hqp hqs
  exact hle q hq z (hu.child_mem hx hz) y hy (h z s hs hz q hq hqp hqs)

private theorem eqEquation.mono_table (hu : namePool U P) (hy : belongs y U)
    (hle : tableLE P U N N') (hx : belongs x U) (h : eqEquation P R N p x y) :
    eqEquation P R N' p x y :=
  ⟨h.1.mono_table hu hy hle hx, h.2.mono_table hu hx hle hy⟩

/-- Existence with maximality among internal post-fixed pairs. -/
private theorem greatestTables (hu : namePool U P) (R : M) :
    ∃ E N, atomicTables P R U E N ∧ ∀ E' N', postfixedTables P R U E' N' →
      tableLE P U E' E ∧ tableLE P U N' N := by
  obtain ⟨E,hE⟩ := table₃ P U P R U (unionEntryF true)
    (fun P R U p x y => ∃ E N, postfixedTables P R U E N ∧ atomLookup E p x y)
    (realize_unionEntry true)
  obtain ⟨N,hN⟩ := table₃ P U P R U (unionEntryF false)
    (fun P R U p x y => ∃ E N, postfixedTables P R U E N ∧ atomLookup N p x y)
    (realize_unionEntry false)
  have hmax : ∀ E' N', postfixedTables P R U E' N' → tableLE P U E' E ∧ tableLE P U N' N := by
    intro E' N' h
    exact ⟨fun p hp x hx y hy h' => (hE p hp x hx y hy).mpr ⟨E',N',h,h'⟩,
      fun p hp x hx y hy h' => (hN p hp x hx y hy).mpr ⟨E',N',h,h'⟩⟩
  have hpost : postfixedTables P R U E N := by
    intro p hp x hx y hy
    constructor
    · intro he
      obtain ⟨E',N',h',he'⟩ := (hE p hp x hx y hy).mp he
      exact ((h' p hp x hx y hy).1 he').mono_table hu hy (hmax E' N' h').2 hx
    · intro hn
      obtain ⟨E',N',h',hn'⟩ := (hN p hp x hx y hy).mp hn
      exact ((h' p hp x hx y hy).2 hn').mono_table hu hy (hmax E' N' h').1 hx
  obtain ⟨F,hF⟩ := table₃ P U P R N eqEquationF eqEquation realize_eqEquation
  obtain ⟨L,hL⟩ := table₃ P U P R E memEquationF memEquation realize_memEquation
  have hef : tableLE P U E F := fun p hp x hx y hy he =>
    (hF p hp x hx y hy).mpr ((hpost p hp x hx y hy).1 he)
  have hnl : tableLE P U N L := fun p hp x hx y hy hn =>
    (hL p hp x hx y hy).mpr ((hpost p hp x hx y hy).2 hn)
  have hstep : postfixedTables P R U F L := by
    intro p hp x hx y hy
    exact ⟨fun hf => ((hF p hp x hx y hy).mp hf).mono_table hu hy hnl hx,
      fun hl => ((hL p hp x hx y hy).mp hl).mono_table hu hy hef hx⟩
  obtain ⟨hfe,hln⟩ := hmax F L hstep
  refine ⟨E,N,⟨hu,fun p hp x hx y hy => ?_⟩,hmax⟩
  exact ⟨⟨(hpost p hp x hx y hy).1,fun h => hfe p hp x hx y hy ((hF p hp x hx y hy).mpr h)⟩,
    ⟨(hpost p hp x hx y hy).2,fun h => hln p hp x hx y hy ((hL p hp x hx y hy).mpr h)⟩⟩

theorem atomicTables_exists (hu : namePool U P) (R : M) :
    ∃ E N, atomicTables P R U E N := by
  obtain ⟨E,N,h,_⟩ := greatestTables hu R
  exact ⟨E,N,h⟩

theorem atomicTables.of_postfixed (hu : namePool U P) (h : postfixedTables P R U E N)
    (hp : belongs p P) (hx : belongs x U) (hy : belongs y U) :
    (atomLookup E p x y → groundForceEq P R p x y) ∧
    (atomLookup N p x y → groundForceMem P R p x y) := by
  obtain ⟨F,L,hFL,hmax⟩ := greatestTables hu R
  obtain ⟨hEF,hNL⟩ := hmax E N h
  exact ⟨fun he => ⟨hp,U,F,L,hx,hy,hFL,hEF p hp x hx y hy he⟩,
    fun hn => ⟨hp,U,F,L,hx,hy,hFL,hNL p hp x hx y hy hn⟩⟩

/-- The diagonal table paired with its induced membership table is
post-fixed. Thus a valid condition forces every name equal to itself. -/
theorem groundForceEq.refl (ho : preorderOn P R) (hp : belongs p P) (hx : groundName P x) :
    groundForceEq P R p x x := by
  obtain ⟨U,hx,hu⟩ := hx
  obtain ⟨E,hE⟩ := table₃ P U P R U (fun _ _ _ _ i j => sameF i j)
    (fun _ _ _ _ a b => a = b) (fun _ _ _ _ i j => realize_same i j)
  obtain ⟨N,hN⟩ := table₃ P U P R E memEquationF memEquation realize_memEquation
  have hpost : postfixedTables P R U E N := by
    intro q hq a ha b hb
    refine ⟨fun he => ?_, (hN q hq a ha b hb).mp⟩
    obtain rfl := (hE q hq a ha b hb).mp he
    have hs : subEquation P R N q a a := by
      intro z s hs hz r hr _ hrs
      have hzU := hu.child_mem ha hz
      apply (hN r hr z hzU a ha).mpr
      intro v hv hvr
      exact ⟨v,hv,ho.1 v hv,s,hs,ho.2.2 v r s hvr hrs,z,hz,
        (hE v hv z hzU z hzU).mpr rfl⟩
    exact ⟨hs,hs⟩
  exact (atomicTables.of_postfixed hu hpost hp hx hx).1 ((hE p hp x hx x hx).mpr rfl)

end Michael.Internal
