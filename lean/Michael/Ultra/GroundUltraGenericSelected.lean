module

public import Michael.Ultra.GroundUltraGenericLayout
public import Michael.Ultra.GroundSlowSelectorMap

/-! # The precise selector-reading requirement for new narrow rows

There are no domination or window conclusions in this requirement.
It only asks that one ground relation at each retained node read the
chosen letters on the branch. Off the tree the selector may be empty.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

namespace GroundGeneric
variable (hg : GroundGeneric P R G) (ho : forcingOrder P R t)

def ultraSelected (w Ω : M) (z D : hg.Extension ho.preorder) : Prop :=
  ∃ T S, T ∈ G ∧ functionOn S T ∧ (∀ s B, graphAt S s B → groundFinitePick Ω w B) ∧
    ∀ i e s B, belongs i w → graphAt z (hg.embed ho i) (hg.embed ho e) →
      groundRestriction (hg.embed ho s) z (hg.embed ho i) → graphAt S s B →
        ∀ V y, graphAt D (hg.embed ho i) V → belongs (hg.embed ho y) V → graphAt B e y

def ultraSelection (w Ω : M) (z E : hg.Extension ho.preorder) : Prop :=
  ∀ D, functionOn D (hg.embed ho w) →
    (∀ i V A, graphAt D i V → graphAt E i A → isSubset V A) →
    (∀ i V j, graphAt D i V → isSuccessor i j → embeds V j) →
      hg.ultraSelected ho w Ω z D

end GroundGeneric
end Michael.Internal
