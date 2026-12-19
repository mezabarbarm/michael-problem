module

public import Michael.Forcing.GroundRegular
public import Michael.Forcing.GroundModelFoundation
public import BooleanValuedAnalysis.FirstOrder.Extensional

/-!
# A forced iterand in a prescribed ground

Comparisons are evaluated on names using the translation of the graph
formula. The order laws below are consequences of forcing the actual
formula for a preorder with a greatest element.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q Z m p x y z : M}

def groundForcedGraph (P R p Z x y : M) : Prop :=
  groundForces P R (graphAtF (0 : Fin 3) 1 2) p ![Z,x,y]

def groundForcedGraphF (P R p Z x y : Fin n) : Code n :=
  groundForcesF (graphAtF (0 : Fin 3) 1 2) P R p ![Z,x,y]

theorem realize_groundForcedGraph (P R p Z x y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundForcedGraphF P R p Z x y).Realize a v ↔
      groundForcedGraph (v P) (v R) (v p) (v Z) (v x) (v y) := by
  rw [groundForcedGraphF,realize_groundForces,groundForcedGraph]
  have he : v ∘ ![Z,x,y] = ![v Z,v x,v y] := by
    funext j
    fin_cases j <;> rfl
  rw [he]

def groundRegularOrder (P R Q Z m : M) : Prop :=
  groundName P Q ∧ groundName P Z ∧ groundName P m ∧
    ∀ p, belongs p P → groundForces P R (forcingOrderF (0 : Fin 3) 1 2) p ![Q,Z,m]

def groundRegularOrderF (P R Q Z m : Fin n) : Code n :=
  groundNameF P Q ⊓ (groundNameF P Z ⊓ (groundNameF P m ⊓
    allQ (impQ (belongsF (Fin.last n) P.castSucc)
      (groundForcesF (forcingOrderF (0 : Fin 3) 1 2) P.castSucc R.castSucc (Fin.last n)
        ![Q.castSucc,Z.castSucc,m.castSucc]))))

theorem realize_groundRegularOrder (P R Q Z m : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularOrderF P R Q Z m).Realize a v ↔
      groundRegularOrder (v P) (v R) (v Q) (v Z) (v m) := by
  have he (p : M) : Fin.snoc v p ∘ ![Q.castSucc,Z.castSucc,m.castSucc] = ![v Q,v Z,v m] := by
    funext j
    fin_cases j <;> simp
  simp only [groundRegularOrderF,groundRegularOrder,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundName,realize_belongs,
    realize_groundForces,Fin.snoc_last,Fin.snoc_castSucc,he]

variable [M ⊨ ZFC.theory]

theorem groundRegularOrder.refl (hz : groundRegularOrder P R Q Z m) (ho : preorderOn P R)
    (hp : belongs p P) (hx : groundName P x) (hm : groundForceMem P R p x Q) :
    groundForcedGraph P R p Z x x := by
  have h := ((groundForces_inf_iff ho hp).mp (hz.2.2.2 p hp)).1
  exact (h.2 x hx).2 p hp (ho.1 _ hp) hm

theorem groundRegularOrder.trans (hz : groundRegularOrder P R Q Z m) (ho : preorderOn P R)
    (hp : belongs p P) (hx : groundName P x) (hy : groundName P y) (hw : groundName P z)
    (hxy : groundForcedGraph P R p Z x y) (hyz : groundForcedGraph P R p Z y z) :
    groundForcedGraph P R p Z x z := by
  have h := ((groundForces_inf_iff ho hp).mp (hz.2.2.2 p hp)).2
  have h := ((groundForces_inf_iff ho hp).mp h).2
  have h := ((groundForces_inf_iff ho hp).mp h).1
  exact (((h.2 x hx).2 y hy).2 z hw).2 p hp (ho.1 _ hp) hxy |>.2 p hp (ho.1 _ hp) hyz

theorem groundRegularOrder.greatest (hz : groundRegularOrder P R Q Z m) (ho : preorderOn P R)
    (hp : belongs p P) : groundForceMem P R p m Q := by
  have h := ((groundForces_inf_iff ho hp).mp (hz.2.2.2 p hp)).2
  have h := ((groundForces_inf_iff ho hp).mp h).2
  have h := ((groundForces_inf_iff ho hp).mp h).2
  exact ((groundForces_inf_iff ho hp).mp h).1

theorem groundRegularOrder.top (hz : groundRegularOrder P R Q Z m) (ho : preorderOn P R)
    (hp : belongs p P) (hx : groundName P x) (hm : groundForceMem P R p x Q) :
    groundForcedGraph P R p Z x m := by
  have h := ((groundForces_inf_iff ho hp).mp (hz.2.2.2 p hp)).2
  have h := ((groundForces_inf_iff ho hp).mp h).2
  have h := ((groundForces_inf_iff ho hp).mp h).2
  have h := ((groundForces_inf_iff ho hp).mp h).2
  exact (h.2 x hx).2 p hp (ho.1 _ hp) hm

/-- Substitution at a single condition, including unbounded formulas. -/
theorem groundForces.transport (ho : preorderOn P R) (hp : belongs p P)
    {φ : Code n} {v w : Fin n → M} (h : groundForces P R φ p v)
    (hv : ∀ j, groundName P (v j)) (hw : ∀ j, groundName P (w j))
    (he : ∀ j, groundForceEq P R p (v j) (w j)) : groundForces P R φ p w := by
  let q : GroundCondition ho := ⟨p,hp⟩
  let a : Fin n → GroundName P := fun j => ⟨v j,hv j⟩
  let b : Fin n → GroundName P := fun j => ⟨w j,hw j⟩
  have ha := (groundBoolean_truth ho q φ a).mpr h
  have hm := BooleanValued.FirstOrder.BoundedFormula.truth_transport_of_le
    (groundBoolean ho) (groundBoolean_lawful ho) φ default default a b (value q)
    (fun i => nomatch i) (fun j => (groundBoolean_eq_iff ho q (a j) (b j)).mpr (he j))
  exact (groundBoolean_truth ho q φ b).mp ((le_inf le_rfl ha).trans hm)

theorem groundForcedGraph.congr {x' y' : M} (h : groundForcedGraph P R p Z x y)
    (ho : preorderOn P R) (hp : belongs p P) (hz : groundName P Z)
    (hx : groundName P x) (hy : groundName P y)
    (hx' : groundName P x') (hy' : groundName P y')
    (hxx : groundForceEq P R p x x') (hyy : groundForceEq P R p y y') :
    groundForcedGraph P R p Z x' y' := by
  apply groundForces.transport ho hp h
  · intro j
    fin_cases j
    · exact hz
    · exact hx
    · exact hy
  · intro j
    fin_cases j
    · exact hz
    · exact hx'
    · exact hy'
  · intro j
    fin_cases j
    · exact groundForceEq.refl ho hp hz
    · exact hxx
    · exact hyy

theorem groundForcedGraph.regular {C : M} (ho : preorderOn P R)
    (hc : groundRegularCarrier P R C) (hz : groundName P Z)
    (hx : groundName P x) (hy : groundName P y) :
    ∃! A, belongs A C ∧ ∀ p, belongs p P → (belongs p A ↔ groundForcedGraph P R p Z x y) := by
  let v : Fin 3 → GroundName P := ![⟨Z,hz⟩,⟨x,hx⟩,⟨y,hy⟩]
  let φ := graphAtF (0 : Fin 3) 1 2
  have he : Subtype.val ∘ v = ![Z,x,y] := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨A,⟨ha,hm⟩,_⟩ := groundBoolean_regular ho hc φ v
  have h (p : M) (hp : belongs p P) : belongs p A ↔ groundForcedGraph P R p Z x y := by
    have hr := (((hc A).mp ha).rep ho).2 ⟨p,hp⟩
    rw [hm,groundBoolean_truth,he] at hr
    exact hr
  refine ⟨A,⟨ha,h⟩,?_⟩
  rintro B ⟨hb,hb'⟩
  apply extensionality
  intro q
  by_cases hq : belongs q P
  · exact (hb' q hq).trans (h q hq).symm
  · exact iff_of_false (fun e => hq (((hc B).mp hb).1.1 q e))
      (fun e => hq (((hc A).mp ha).1.1 q e))

end Michael.Internal
