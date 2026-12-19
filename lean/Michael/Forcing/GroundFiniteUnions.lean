module

public import Michael.Forcing.GroundBaire
public import Michael.Forcing.GroundCountable

/-! # Finite unions and restricted finite images inside the ground model -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w A B D S f x : M}

theorem groundFinite.values_bounded_on (hw : omegaSet w) (hs : groundFinite S w)
    (hf : functionGraph f D w) (hSD : isSubset S D) :
    ∃ k, belongs k w ∧ groundValuesBound f S k := by
  obtain ⟨g,hg,hg'⟩ := ground_definable_function S w (graphAtF 0 1 2) ![f]
    (graphAt f) (fun _ _ => realize_graphAt _ _ _ _ _)
    (fun i hi => by
      obtain ⟨y,_,hy,hu⟩ := hf.2 i (hSD i hi)
      exact ⟨y,hy,hu⟩)
    (fun i hi y hiy => hf.value (hSD i hi) hiy)
  obtain ⟨k,hk,hbound⟩ := hs.values_bounded hw hg
  exact ⟨k,hk,fun i y hi hiy => hbound i y hi ((hg' i hi y).mpr hiy)⟩

theorem groundFinite.union (hw : omegaSet w) (ha : groundFinite A w)
    (hb : groundFinite B w) (hD : ∀ x, belongs x D → belongs x A ∨ belongs x B) :
    groundFinite D w := by
  obtain ⟨f,hf,hfi⟩ := embeds_union_omega hw (ha.countable hw) (hb.countable hw) hD
  obtain ⟨S,hS,_⟩ := ground_intersection_set A D
  obtain ⟨T,hT,_⟩ := ground_intersection_set B D
  have hSA : isSubset S A := fun i hi => ((hS i).mp hi).1
  have hSD : isSubset S D := fun i hi => ((hS i).mp hi).2
  have hTB : isSubset T B := fun i hi => ((hT i).mp hi).1
  have hTD : isSubset T D := fun i hi => ((hT i).mp hi).2
  obtain ⟨a,haW,hfa⟩ := (ha.of_subset hSA).values_bounded_on hw hf hSD
  obtain ⟨b,hbW,hfb⟩ := (hb.of_subset hTB).values_bounded_on hw hf hTD
  obtain ⟨k,hk,hak,hbk⟩ := hw.bound_step haW hbW
  have bound (i y : M) (hiy : graphAt f i y) : belongs y k := by
    have hi := (show functionOn f D from ⟨w,hf⟩).domain hiy
    rcases hD i hi with hiA | hiB
    · exact hak y (hfa i y ((hS i).mpr ⟨hiA,hi⟩) hiy)
    · exact (hw.member_ordinal hk).1 b hbk y (hfb i y ((hT i).mpr ⟨hiB,hi⟩) hiy)
  exact ⟨k,hk,f,hf.restrict_range bound,hfi⟩

theorem groundFinite.singleton (hw : omegaSet w) (hS : singletonSet S x) :
    groundFinite S w := by
  obtain ⟨e,heW,he⟩ := hw.1.1
  obtain ⟨i,hiW,hi⟩ := hw.1.2 e heW
  have hei : belongs e i := (hi e).mpr (.inr rfl)
  refine ⟨i,hiW,?_⟩
  apply ground_injection S i (sameF 0 2) ![e] (fun _ y => e = y)
    (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨e,rfl,fun _ h => h.symm⟩)
    (fun _ _ _ h => h ▸ hei)
  intro a ha b hb _ _ _
  exact ((hS a).mp ha).trans ((hS b).mp hb).symm

end Michael.Internal
