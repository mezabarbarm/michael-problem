module

public import Michael.Forcing.GroundProductTopology
public import Michael.Forcing.GroundForcedTheory

/-!
# From internal product subcovers to the Michael sentence

The bridge uses exactly the predicates and quantifiers of Statement.
It applies to any model of ZFC, including generic extensions with
nonstandard natural numbers.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundProductSubcovers (w B : M) : Prop :=
  ∀ X T P F, topology X T → lindelof X T w → cartesian P X B → covers P F →
    (∀ U, belongs U F → productOpen U P X T B w) →
      ∃ D, isSubset D F ∧ embeds D w ∧ covers P D

def groundProductSubcoversF (w B : Fin n) : Code n :=
  let X := (Fin.last n).castSucc.castSucc.castSucc
  let T := (Fin.last (n+1)).castSucc.castSucc
  let P := (Fin.last (n+2)).castSucc
  let F := Fin.last (n+3)
  let w' := w.castSucc.castSucc.castSucc.castSucc
  let B' := B.castSucc.castSucc.castSucc.castSucc
  let U := Fin.last (n+4)
  allQ (allQ (allQ (allQ (impQ
    (topologyF X T ⊓ (lindelofF X T w' ⊓ (cartesianF P X B' ⊓
      (coversF P F ⊓ allQ (impQ (belongsF U F.castSucc)
        (productOpenF U P.castSucc X.castSucc T.castSucc B'.castSucc w'.castSucc))))))
    (exQ (isSubsetF U F.castSucc ⊓ (embedsF U w'.castSucc ⊓ coversF P.castSucc U)))))))

theorem realize_groundProductSubcovers (w B : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundProductSubcoversF w B).Realize e v ↔ groundProductSubcovers (v w) (v B) := by
  simp only [groundProductSubcoversF,groundProductSubcovers,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_topology,realize_lindelof,realize_cartesian,
    realize_covers,realize_belongs,realize_productOpen,realize_isSubset,realize_embeds,
    Fin.snoc_last,Fin.snoc_castSucc,and_imp]

def groundCoveringPrinciple (M : Type u) [language.Structure M] : Prop :=
  ∃ w B : M, omegaSet w ∧ baireSpace B w ∧ groundProductSubcovers w B

def groundCoveringPrincipleF : language.Sentence :=
  exQ (exQ (omegaSetF 0 ⊓ (baireSpaceF 1 0 ⊓ groundProductSubcoversF 0 1)))

theorem realize_groundCoveringPrinciple (M : Type u) [language.Structure M] :
    (M ⊨ groundCoveringPrincipleF) ↔ groundCoveringPrinciple M := by
  change BoundedFormula.Realize groundCoveringPrincipleF (default : Empty → M)
    (default : Fin 0 → M) ↔ _
  simp only [groundCoveringPrincipleF,groundCoveringPrinciple,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_omegaSet,
    realize_baireSpace,realize_groundProductSubcovers]
  rfl

variable [M ⊨ ZFC.theory] {w B : M}

theorem ground_noMichael_of_subcovers (hw : omegaSet w) (hB : baireSpace B w)
    (h : groundProductSubcovers w B) : noMichael M := by
  refine ⟨w,B,hw,hB,?_⟩
  rintro X T ⟨ht,hl⟩
  obtain ⟨P,hP,_⟩ := ground_product X B
  have hp : cartesian P X B := hP
  obtain ⟨S,hS,hST⟩ := ground_product_topology hw hp ht
  refine ⟨P,S,hp,hS,hST,?_⟩
  rintro F ⟨hf,hcov⟩
  exact h X T P F ht hl hp hcov (fun U hu => (hS U).mp (hf U hu))

theorem groundCoveringPrinciple.noMichael (h : groundCoveringPrinciple M) : noMichael M := by
  obtain ⟨w,B,hw,hB,h⟩ := h
  exact ground_noMichael_of_subcovers hw hB h

theorem groundForces.noMichael_of_covering {P R t p : M} (ho : forcingOrder P R t)
    (hp : belongs p P) (h : groundForces P R groundCoveringPrincipleF p default) :
    groundForces P R noMichaelF p default := by
  have himp := ho.forces_of_models hp (groundCoveringPrincipleF.imp noMichaelF) (by
    intro N _ hN
    let : N ⊨ ZFC.theory := hN
    change (N ⊨ groundCoveringPrincipleF) → (N ⊨ noMichaelF)
    intro h
    exact (realize_noMichael N).mpr ((realize_groundCoveringPrinciple N).mp h).noMichael)
  exact himp.2 p hp (ho.1 p hp) h

end Michael.Internal
