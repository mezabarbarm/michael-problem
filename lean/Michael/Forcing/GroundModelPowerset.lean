module

public import Michael.Forcing.GroundModelSeparation
import all BooleanValuedAnalysis.SetTheory.ZF.PowersetAxiom

/-!
# Powersets in the generic quotient

For a pool U containing the name a, every subset of the value of a has
a representative with entries in U × P. A single larger internal pool
contains all these representatives. One more definable cut of that pool
gives the exact powerset in the extension.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R U : M} {G : Set M}

/-- Close a ground pool under all internal names whose children are in U. -/
theorem namePool.enlarge (hu : namePool U P) :
    ∃ W, namePool W P ∧ ∀ y, groundName P y →
      (∀ z s, graphAt y z s → belongs z U) → belongs y W := by
  obtain ⟨B,hB⟩ := ground_pair_bound U P
  obtain ⟨T,hT⟩ := ground_powerset B
  obtain ⟨S,hS⟩ := ground_separate T
    (allQ (impQ (belongsF 3 2) (nameEntryF 3 0 1))) ![U,P]
  simp only [allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_belongs,realize_nameEntry] at hS
  have hS' : ∀ y, belongs y S ↔ belongs y T ∧
      ∀ d, belongs d y → nameEntry d U P := hS
  obtain ⟨W,hW⟩ := ground_union₂ U S
  refine ⟨W,?_,?_⟩
  · intro y hy d hd
    have he : nameEntry d U P := ((hW y).mp hy).elim
      (fun h => hu _ h d hd) (fun h => ((hS' _).mp h).2 d hd)
    obtain ⟨z,hz,h⟩ := he
    exact ⟨z,(hW z).mpr (.inl hz),h⟩
  · intro y hy h
    have he (d : M) (hd : belongs d y) : nameEntry d U P := by
      obtain ⟨z,_,s,hs,hp⟩ := hy.entry hd
      exact ⟨z,h z s ⟨d,hd,hp⟩,s,hs,hp⟩
    refine (hW y).mpr (.inr ((hS' y).mpr ⟨(hT y).mpr ?_,he⟩))
    intro d hd
    obtain ⟨z,hz,s,hs,hp⟩ := he d hd
    exact hB z hz s hs d hp

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : preorderOn P R)
include hg ho

theorem powerset (A : hg.Extension ho) : ∃ T, powerSet T A := by
  obtain ⟨a,rfl⟩ := hg.interpret_surjective ho A
  obtain ⟨U,ha,hu⟩ := a.property
  obtain ⟨W,hw,hbig⟩ := hu.enlarge
  obtain ⟨b,_,hb⟩ := hg.pool_cut ho hw (isSubsetF 1 0) ![hg.interpret ho a]
  refine ⟨hg.interpret ho b,fun Y => ?_⟩
  rw [hb Y,realize_isSubset]
  refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
  obtain ⟨y,hchild,hy'⟩ := hg.pool_cut ho hu (belongsF 1 0) ![Y]
  refine ⟨y,hbig _ y.property hchild,hg.extensional ho ?_⟩
  intro x
  rw [hy',realize_belongs]
  refine ⟨fun hx => ⟨?_,hx⟩,And.right⟩
  obtain ⟨s,_,z,hz,rfl⟩ := (hg.belongs_iff_entry ho x a).mp (hy x hx)
  exact ⟨⟨z,a.property.child hz⟩,hu.child_mem ha hz,rfl⟩

theorem powerset_axiom : hg.Extension ho ⊨ ZF.powerset := by
  change (allQ (exQ (powerSetF 1 0))).Realize (default : Empty → hg.Extension ho) default
  simp only [allQ,exQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,realize_powerSet]
  exact hg.powerset ho

end GroundGeneric
end Michael.Internal
