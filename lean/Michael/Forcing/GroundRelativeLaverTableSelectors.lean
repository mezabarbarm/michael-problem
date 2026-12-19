module

public import Michael.Forcing.GroundRelativeLaverTableRequest

/-! # One ground graph of tests and selectors

H(x)=(T,J), where T is the exact projection of the test on the
conditions of P and J chooses a witness for each d in T. Both graphs
are constructed internally. No validity or density assumptions are
needed to form the table, even for a set I containing malformed codes. -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R t w I H X U x d f g E Y A T J z : M}

def groundLaverTestRow (P R t w x T J : M) : Prop :=
  (∀ d, belongs d T ↔ belongs d P ∧ ∃ A, groundLaverRequest P R t w x d A) ∧
    functionOn J T ∧ ∀ d A, graphAt J d A → groundLaverRequest P R t w x d A

def groundLaverTestTable (P R t w I H : M) : Prop :=
  functionOn H I ∧ ∀ x z, graphAt H x z →
    ∃ T J, pairCode z T J ∧ groundLaverTestRow P R t w x T J

/-- Free parameters P,R,t,w,x,z; bound variables T,J,d,A. -/
def groundLaverTestRowCode : Code 6 :=
  let φ : Code 9 := belongsF 8 0 ⊓ exQ (groundLaverRequestF 0 1 2 3 4 8 9)
  exQ (exQ (pairCodeF 5 6 7 ⊓
    (allQ (impQ (belongsF 8 6) φ ⊓ impQ φ (belongsF 8 6)) ⊓
      (functionOnF 7 6 ⊓ allQ (allQ (impQ (graphAtF 7 8 9)
        (groundLaverRequestF 0 1 2 3 4 8 9)))))))

theorem realize_groundLaverTestRowCode (P R t w x z : M) :
    groundLaverTestRowCode.Realize default (Fin.snoc (Fin.snoc ![P,R,t,w] x) z) ↔
      ∃ T J, pairCode z T J ∧ groundLaverTestRow P R t w x T J := by
  simp only [groundLaverTestRowCode,groundLaverTestRow,exQ,allQ,impQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_pairCode,realize_belongs,realize_functionOn,
    realize_graphAt,realize_groundLaverRequest,← iff_iff_implies_and_implies]
  rfl

variable [M ⊨ ZFC.theory]

omit [M ⊨ ZFC.theory] in
theorem groundLaverTestTable.entry (h : groundLaverTestTable P R t w I H)
    (hx : belongs x I) : ∃ T J, atomLookup H x T J ∧ groundLaverTestRow P R t w x T J := by
  obtain ⟨z,hz,_⟩ := h.1.entry hx
  obtain ⟨T,J,hp,he⟩ := h.2 x z hz
  exact ⟨T,J,⟨z,hp,hz⟩,he⟩

theorem groundLaverTestTable.read (h : groundLaverTestTable P R t w I H)
    (he : atomLookup H x T J) : groundLaverTestRow P R t w x T J := by
  obtain ⟨z,hp,hz⟩ := he
  obtain ⟨T',J',hp',h'⟩ := h.2 x z hz
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  exact h'

theorem groundLaverTestTable.row (P R t w x : M) : ∃ T J, groundLaverTestRow P R t w x T J := by
  let v : Fin 5 → M := ![P,R,t,w,x]
  let φ : Code 7 := groundLaverRequestF 0 1 2 3 4 5 6
  have eq (d A : M) : φ.Realize default (Fin.snoc (Fin.snoc v d) A) ↔
      groundLaverRequest P R t w x d A := realize_groundLaverRequest _ _ _ _ _ _ _ _ _
  obtain ⟨T,hT⟩ := ground_separate P (exQ φ) v
  simp only [exQ,BoundedFormula.realize_ex,eq] at hT
  obtain ⟨J,hJ,hchoice⟩ := ground_uniformize T φ v
    (by intro d hd; simp only [eq]; exact ((hT _).mp hd).2)
  exact ⟨T,J,hT,hJ,fun d A he => (eq d A).mp (hchoice _ _ he)⟩

theorem ground_laver_test_table (P R t w I : M) : ∃ H, groundLaverTestTable P R t w I H := by
  obtain ⟨H,hH,h⟩ := ground_uniformize I groundLaverTestRowCode ![P,R,t,w] (by
    intro x _
    obtain ⟨T,J,he⟩ := groundLaverTestTable.row P R t w x
    obtain ⟨z,hz⟩ := pairCode_exists T J
    exact ⟨z,(realize_groundLaverTestRowCode _ _ _ _ _ _).mpr ⟨T,J,hz,he⟩⟩)
  exact ⟨H,hH,fun x z hz => (realize_groundLaverTestRowCode _ _ _ _ _ _).mp (h x z hz)⟩

end Michael.Internal
