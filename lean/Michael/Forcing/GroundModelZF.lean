module

public import Michael.Forcing.GroundModelBasic
public import Michael.Forcing.GroundModelInfinity
public import Michael.Forcing.GroundModelPowerset
public import Michael.Forcing.GroundFormulaSchemas

/-!
# All ZF axioms in the extension over the prescribed ground

Every fixed axiom and every instance of Separation, Collection and
Replacement is checked for the quotient of its internal names.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal.GroundGeneric

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R t : M} {G : Set M}

theorem zf (hg : GroundGeneric P R G) (ho : forcingOrder P R t) :
    hg.Extension ho.preorder ⊨ ZF.theory where
  realize_of_mem φ h := by
    cases h with
    | extensionality => exact hg.extensionality_axiom ho.preorder
    | emptySet => exact hg.empty_axiom ho.preorder
    | pairing => exact hg.pairing_axiom ho.preorder ho
    | union => exact hg.union_axiom ho.preorder
    | powerset => exact hg.powerset_axiom ho.preorder
    | infinity => exact hg.infinity_axiom ho
    | foundation => exact hg.foundation_axiom ho.preorder
    | separation ψ => exact hg.separation_axiom ho.preorder ψ
    | collection ψ => exact hg.collection_axiom ho.preorder ψ
    | replacement ψ => exact hg.replacement_axiom ho.preorder ψ

end Michael.Internal.GroundGeneric
