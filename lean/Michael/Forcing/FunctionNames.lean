module

public import Michael.Forcing.Pairs
public import Michael.Forcing.Generic
public import Michael.Forcing.ChainCondition

/-! Function graphs in Boolean-valued models and preservation of ground sizes. -/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

variable {M : Type*} [language.Structure M] {n : ℕ}

def surjectiveGraph (f X Y : M) : Prop :=
  functionGraph f X Y ∧ ∀ y,belongs y Y → ∃ x,belongs x X ∧ graphAt f x y

def surjectiveGraphF (f X Y : Fin n) : Code n :=
  (functionGraphF f X Y) ⊓
    allQ (impQ (belongsF (Fin.last n) Y.castSucc)
      (exQ ((belongsF (Fin.last (n+1)) X.castSucc.castSucc) ⊓
        (graphAtF f.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc))))

theorem realize_surjectiveGraph (f X Y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (surjectiveGraphF f X Y).Realize a v ↔ surjectiveGraph (v f) (v X) (v Y) := by
  simp only [surjectiveGraphF,surjectiveGraph,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    realize_functionGraph,realize_belongs,realize_graphAt,allQ,impQ,exQ,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem functionGraph.uniqueAt {f X Y x a b : M} (h : functionGraph f X Y)
    (hx : belongs x X) (ha : graphAt f x a) (hb : graphAt f x b) : a = b := by
  obtain ⟨y,_,_,hy⟩ := h.2 x hx
  exact (hy a ha).trans (hy b hb).symm

end Michael.Internal

namespace Michael.Forcing

open Michael.Internal

universe u

variable {C : Type u} [CompleteBooleanAlgebra C]

def graphValue (f x y : BVSet.{u,u} C) : C := ordered x y ∈ᴮ f

noncomputable def functionValue (f X Y : BVSet.{u,u} C) : C :=
  truth (functionGraphF (0 : Fin 3) 1 2) (fun e : Empty => nomatch e) ![f,X,Y]

noncomputable def surjectionValue (f X Y : BVSet.{u,u} C) : C :=
  truth (surjectiveGraphF (0 : Fin 3) 1 2) (fun e : Empty => nomatch e) ![f,X,Y]

theorem graphValue_quotient (J : Order.Ideal C) [J.IsPrime]
    (f x y : BVSet.{u,u} C) :
    graphAt (quotientName J f) (quotientName J x) (quotientName J y) ↔
      graphValue f x y ∉ J := by
  rw [graphAt_iff (ordered_quotient J x y),belongs_quotientName]
  rfl

theorem functionValue_quotient (J : Order.Ideal C) [J.IsPrime]
    (f X Y : BVSet.{u,u} C) :
    functionGraph (quotientName J f) (quotientName J X) (quotientName J Y) ↔
      functionValue f X Y ∉ J := by
  have h := realize_iff_accepted J (functionGraphF (0 : Fin 3) 1 2)
    (fun e : Empty => nomatch e) ![f,X,Y]
  simpa [realize_functionGraph,functionValue] using h

theorem surjectionValue_quotient (J : Order.Ideal C) [J.IsPrime]
    (f X Y : BVSet.{u,u} C) :
    surjectiveGraph (quotientName J f) (quotientName J X) (quotientName J Y) ↔
      surjectionValue f X Y ∉ J := by
  have h := realize_iff_accepted J (surjectiveGraphF (0 : Fin 3) 1 2)
    (fun e : Empty => nomatch e) ![f,X,Y]
  simpa [realize_surjectiveGraph,surjectionValue] using h

theorem surjectionValue_function (f X Y : BVSet.{u,u} C) :
    surjectionValue f X Y ≤ functionValue f X Y := by
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  exact (functionValue_quotient J f X Y).mp ((surjectionValue_quotient J f X Y).mpr hr).1

theorem graphValue_extensional_left (f y : BVSet.{u,u} C) :
    Extensional (fun x => graphValue f x y) := by
  intro x z
  have he : (x =ᴮ z) ≤ (ordered x y =ᴮ ordered z y) := by
    rw [bvEq_ordered,bvEq_refl,inf_top_eq]
  exact (inf_le_inf he le_rfl).trans (mem_congr_left (ordered x y) (ordered z y) f)

theorem graphValue_extensional_right (f x : BVSet.{u,u} C) :
    Extensional (graphValue f x) := by
  intro y z
  have he : (y =ᴮ z) ≤ (ordered x y =ᴮ ordered x z) := by
    rw [bvEq_ordered,bvEq_refl,top_inf_eq]
  exact (inf_le_inf he le_rfl).trans (mem_congr_left (ordered x y) (ordered x z) f)

theorem check_mem_family_top {A : Type u} (a : A → PSet.{u}) (i : A) :
    (check (a i) ∈ᴮ check (PSet.mk A a) : C) = ⊤ := by
  simp only [check_mk,mem_mk,top_inf_eq]
  apply top_unique
  exact le_iSup_of_le i (bvEq_refl (check (a i))).ge

theorem functionValue_unique (f X Y x a b : BVSet.{u,u} C) :
    functionValue f X Y ⊓ (x ∈ᴮ X) ⊓ graphValue f x a ⊓ graphValue f x b ≤ (a =ᴮ b) := by
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨hr,hb⟩ := (accepted_inf J).mp hr
  obtain ⟨hr,ha⟩ := (accepted_inf J).mp hr
  obtain ⟨hf,hx⟩ := (accepted_inf J).mp hr
  apply (quotientName_eq J a b).mp
  exact ((functionValue_quotient J f X Y).mpr hf).uniqueAt
    ((belongs_quotientName J x X).mpr hx)
    ((graphValue_quotient J f x a).mpr ha) ((graphValue_quotient J f x b).mpr hb)

theorem functionValue_total (f X Y x : BVSet.{u,u} C) :
    functionValue f X Y ⊓ (x ∈ᴮ X) ≤ ⨆ y,(y ∈ᴮ Y) ⊓ graphValue f x y := by
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨hf,hx⟩ := (accepted_inf J).mp hr
  obtain ⟨y,hy,hxy,_⟩ := ((functionValue_quotient J f X Y).mpr hf).2
    (quotientName J x) ((belongs_quotientName J x X).mpr hx)
  obtain ⟨y,rfl⟩ := quotientName_surjective J y
  intro hn
  exact accepted_meet J ((belongs_quotientName J y Y).mp hy)
    ((graphValue_quotient J f x y).mp hxy)
    (J.lower (le_iSup (fun z : BVSet.{u,u} C => (z ∈ᴮ Y) ⊓ graphValue f x z) y) hn)

theorem surjectionValue_range (f X Y y : BVSet.{u,u} C) :
    surjectionValue f X Y ⊓ (y ∈ᴮ Y) ≤ ⨆ x,(x ∈ᴮ X) ⊓ graphValue f x y := by
  apply (forces_iff_prime _ _).mpr
  intro J hJ hr
  obtain ⟨hf,hy⟩ := (accepted_inf J).mp hr
  obtain ⟨x,hx,hxy⟩ := ((surjectionValue_quotient J f X Y).mpr hf).2
    (quotientName J y) ((belongs_quotientName J y Y).mpr hy)
  obtain ⟨x,rfl⟩ := quotientName_surjective J x
  intro hn
  exact accepted_meet J ((belongs_quotientName J x X).mp hx)
    ((graphValue_quotient J f x y).mp hxy)
    (J.lower (le_iSup (fun z : BVSet.{u,u} C => (z ∈ᴮ X) ⊓ graphValue f z y) x) hn)

variable {I A : Type u}

theorem functionValue_checked_unique (f : BVSet.{u,u} C)
    (ι : I → PSet.{u}) (a : A → PSet.{u})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j) (r : C)
    (hf : r ≤ functionValue f (check (PSet.mk I ι)) (check (PSet.mk A a)))
    (i : I) (x y : A) (hxy : x ≠ y) :
    r ⊓ graphValue f (check (ι i)) (check (a x)) ⊓
      graphValue f (check (ι i)) (check (a y)) = ⊥ := by
  have h := functionValue_unique f (check (PSet.mk I ι)) (check (PSet.mk A a))
    (check (ι i)) (check (a x)) (check (a y))
  rw [check_mem_family_top,inf_top_eq,
    check_bvEq_bot_of_not_equiv (fun he => hxy (ha x y he))] at h
  exact bot_unique ((inf_le_inf (inf_le_inf hf le_rfl) le_rfl).trans h)

theorem functionValue_checked_total (f : BVSet.{u,u} C)
    (ι : I → PSet.{u}) (a : A → PSet.{u}) (i : I) :
    functionValue f (check (PSet.mk I ι)) (check (PSet.mk A a)) ≤
      ⨆ x,graphValue f (check (ι i)) (check (a x)) := by
  have h := functionValue_total f (check (PSet.mk I ι)) (check (PSet.mk A a)) (check (ι i))
  rwa [check_mem_family_top,inf_top_eq,
    exists_check_family a (graphValue_extensional_right f (check (ι i)))] at h

theorem surjectionValue_checked_range (f : BVSet.{u,u} C)
    (ι : I → PSet.{u}) (a : A → PSet.{u}) (x : A) :
    surjectionValue f (check (PSet.mk I ι)) (check (PSet.mk A a)) ≤
      ⨆ i,graphValue f (check (ι i)) (check (a x)) := by
  have h := surjectionValue_range f (check (PSet.mk I ι)) (check (PSet.mk A a)) (check (a x))
  rwa [check_mem_family_top,inf_top_eq,
    exists_check_family ι (graphValue_extensional_left f (check (a x)))] at h

/-- The Boolean value of a collapsing surjection is zero. All possible
function graphs, including mixed names, are quantified by f. -/
theorem BooleanChainCondition.surjectionValue_eq_bot {κ : Cardinal.{u}}
    (h : BooleanChainCondition C κ) (hk : κ.IsRegular)
    (hκ : κ ≤ Cardinal.mk A) (hI : Cardinal.mk I < Cardinal.mk A)
    (ι : I → PSet.{u}) (a : A → PSet.{u})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j) (f : BVSet.{u,u} C) :
    surjectionValue f (check (PSet.mk I ι)) (check (PSet.mk A a)) = ⊥ := by
  by_contra hr
  let r := surjectionValue f (check (PSet.mk I ι)) (check (PSet.mk A a))
  have hf : r ≤ functionValue f (check (PSet.mk I ι)) (check (PSet.mk A a)) :=
    surjectionValue_function f _ _
  exact h.no_surjection hk hκ hI r hr
    (fun i x => graphValue f (check (ι i)) (check (a x)))
    (functionValue_checked_unique f ι a ha r hf) (surjectionValue_checked_range f ι a)

/-- Every prime quotient satisfies the corresponding internal prohibition.
Its quantifier ranges over all sets of the quotient, not only checked graphs. -/
theorem BooleanChainCondition.no_internal_surjection {κ : Cardinal.{u}}
    (h : BooleanChainCondition C κ) (hk : κ.IsRegular)
    (hκ : κ ≤ Cardinal.mk A) (hI : Cardinal.mk I < Cardinal.mk A)
    (ι : I → PSet.{u}) (a : A → PSet.{u})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j)
    (J : Order.Ideal C) [J.IsPrime] (f : QuotModel J) :
    ¬ surjectiveGraph f (ground J (PSet.mk I ι)) (ground J (PSet.mk A a)) := by
  obtain ⟨f,rfl⟩ := quotientName_surjective J f
  rw [ground,ground,surjectionValue_quotient,
    h.surjectionValue_eq_bot hk hκ hI ι a ha f]
  exact fun hn => hn J.bot_mem

end Michael.Forcing
