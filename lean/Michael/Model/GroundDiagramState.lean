module

public import Michael.Forcing.GroundRelativeLaverPredensityOrders
public import Michael.Model.GroundSumLocalProgram

/-!
# Local reading states for arbitrary projected orders

This does not assume that the orders are literally the history layers
of the model. In particular the state and its successor can be used in
a prefix extension. All readings are from a small set in the hull.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {k : ℕ}
variable {w U S L b B W H n P R π Y p V : M}

def groundDiagramState (w U S L b B W H n P R π Y p V : M) : Prop :=
  ∃ X, belongs p P ∧ groundMasterOn P R U p ∧ isSubset X S ∧ isSubset X U ∧
    groundProjectedPredense R π X p ∧ groundThread P R π X V ∧
    (∀ a x, graphAt R a p → graphAt V a x → groundWordFits w B R Y H a x) ∧
    ∀ K, graphAt H n K → ∀ a x, graphAt V a x → ∃ z, belongs z K ∧ groundRowBelow L b B W n x z

def groundDiagramStateF (w U S L b B W H n P R π Y p V : Fin k) : Code k := groundReindex
  (exQ (belongsF 13 9 ⊓ (groundMasterOnF 9 10 1 13 ⊓ (isSubsetF 15 2 ⊓ (isSubsetF 15 1 ⊓
    (groundProjectedPredenseF 10 11 15 13 ⊓ (groundThreadF 9 10 11 15 14 ⊓
    (allQ (allQ (impQ (graphAtF 10 16 13) (impQ (graphAtF 14 16 17)
      (groundWordFitsF 0 5 10 12 7 16 17)))) ⊓
    allQ (impQ (graphAtF 7 8 16) (allQ (allQ (impQ (graphAtF 14 17 18)
      (exQ (belongsF 19 16 ⊓ groundRowBelowF 3 4 5 6 8 18 19))))))))))))))
    ![w,U,S,L,b,B,W,H,n,P,R,π,Y,p,V]

theorem realize_groundDiagramState (w U S L b B W H n P R π Y p V : Fin k)
    (e : Empty → M) (v : Fin k → M) :
    (groundDiagramStateF w U S L b B W H n P R π Y p V).Realize e v ↔
      groundDiagramState (v w) (v U) (v S) (v L) (v b) (v B) (v W) (v H) (v n)
        (v P) (v R) (v π) (v Y) (v p) (v V) := by
  simp only [groundDiagramStateF,groundDiagramState,realize_groundReindex,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,realize_groundMasterOn,
    realize_isSubset,realize_groundProjectedPredense,realize_groundThread,realize_groundWordFits,
    realize_groundRowBelow]
  rfl

variable {x n' p' V' : M}

def groundDiagramLabel (x n p V : M) : Prop := ∃ z, pairCode x n z ∧ pairCode z p V

def groundDiagramLabelF (x n p V : Fin k) : Code k := groundReindex
  (exQ (pairCodeF 0 1 4 ⊓ pairCodeF 4 2 3)) ![x,n,p,V]

omit [M ⊨ ZFC.theory] in
theorem realize_groundDiagramLabel (x n p V : Fin k) (e : Empty → M) (v : Fin k → M) :
    (groundDiagramLabelF x n p V).Realize e v ↔ groundDiagramLabel (v x) (v n) (v p) (v V) := by
  simp only [groundDiagramLabelF,groundDiagramLabel,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_pairCode]
  rfl

theorem groundDiagramLabel.inj (h : groundDiagramLabel x n p V)
    (h' : groundDiagramLabel x n' p' V') : n = n' ∧ p = p' ∧ V = V' := by
  obtain ⟨a,ha,ha'⟩ := h
  obtain ⟨b,hb,hb'⟩ := h'
  obtain ⟨he,rfl⟩ := ha.inj hb
  exact ⟨he,ha'.inj hb'⟩

def groundDiagramNode (w U S L b B W H J A D E F n i p V : M) : Prop :=
  ∃ P R π Y, graphAt J n i ∧ graphAt A n P ∧ graphAt D n R ∧ graphAt E n π ∧ graphAt F n Y ∧
    groundDiagramState w U S L b B W H n P R π Y p V

def groundDiagramNodeF (w U S L b B W H J A D E F n i p V : Fin k) : Code k := groundReindex
  (exQ (exQ (exQ (exQ (graphAtF 8 13 14 ⊓ (graphAtF 9 13 17 ⊓ (graphAtF 10 13 18 ⊓
    (graphAtF 11 13 19 ⊓ (graphAtF 12 13 20 ⊓
    groundDiagramStateF 0 1 2 3 4 5 6 7 13 17 18 19 20 15 16))))))))) ![w,U,S,L,b,B,W,H,J,A,D,E,F,n,i,p,V]

theorem realize_groundDiagramNode (w U S L b B W H J A D E F n i p V : Fin k)
    (e : Empty → M) (v : Fin k → M) :
    (groundDiagramNodeF w U S L b B W H J A D E F n i p V).Realize e v ↔
      groundDiagramNode (v w) (v U) (v S) (v L) (v b) (v B) (v W) (v H)
        (v J) (v A) (v D) (v E) (v F) (v n) (v i) (v p) (v V) := by
  simp only [groundDiagramNodeF,groundDiagramNode,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_groundDiagramState]
  rfl

def groundDiagramTransitions (w U S L b B W H J A D E F : M) : Prop :=
  ∀ n i p V, belongs n w → groundDiagramNode w U S L b B W H J A D E F n i p V →
    ∀ m, isSuccessor n m → ∃ j q V' τ,
      groundDiagramNode w U S L b B W H J A D E F m j q V' ∧ graphAt τ q p ∧
      (∀ Q Z P R, graphAt A m Q → graphAt D m Z → graphAt A n P → graphAt D n R →
        GroundProjection τ Q Z P R) ∧
      (∀ π σ, graphAt E n π → graphAt E m σ →
        ∀ x d a, graphAt σ x d → graphAt τ d a → graphAt π x a) ∧
      ∀ R Z, graphAt D n R → graphAt D m Z → ∀ d y a, graphAt Z d q →
        graphAt V' d y → graphAt τ d a → ∃ x, graphAt V a x ∧ graphAt L y x

end Michael.Internal
