module

public import Michael.Forcing.InternalFilter

/-!
# A named iterand and its small family of comparison values

The data are the names of a carrier, a binary relation and its largest
element. The iterand hypotheses are ordinary internal preorder and
separativity statements at every prime quotient. We derive Boolean
comparison laws for all total coordinate names.
-/

@[expose] public section

open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory

namespace Michael.Internal

variable {M : Type*} [language.Structure M]

def greatestOn (A R t : M) : Prop :=
  belongs t A ∧ ∀ x, belongs x A → graphAt R x t

def separativeOn (A R : M) : Prop :=
  ∀ x y, belongs x A → belongs y A → ¬ graphAt R x y →
    ∃ z, belongs z A ∧ graphAt R z x ∧
      ∀ w, belongs w A → graphAt R w z → ¬ graphAt R w y

end Michael.Internal

namespace Michael.Iteration

open Forcing Internal

universe u

variable {𝔹 : Type u} [CompleteBooleanAlgebra 𝔹]

/-- The set and order relation are names, and the latter is interpreted
as an internal graph of Kuratowski pairs. -/
structure Iterand (𝔹 : Type u) [CompleteBooleanAlgebra 𝔹] where
  carrier : BVSet.{u,u} 𝔹
  graph : BVSet.{u,u} 𝔹
  greatest : BVSet.{u,u} 𝔹
  order : ∀ I : Order.Ideal 𝔹, ∀ [I.IsPrime],
    preorderOn (quotientName I carrier) (quotientName I graph)
  top : ∀ I : Order.Ideal 𝔹, ∀ [I.IsPrime],
    greatestOn (quotientName I carrier) (quotientName I graph) (quotientName I greatest)

namespace Iterand

variable (Q : Iterand 𝔹)

abbrev Coord := MemberCode Q.carrier

def Separative : Prop := ∀ I : Order.Ideal 𝔹, ∀ [I.IsPrime],
  separativeOn (quotientName I Q.carrier) (quotientName I Q.graph)

/-- The comparison of raw names. -/
def cmp (x y : BVSet.{u,u} 𝔹) : 𝔹 := ordered x y ∈ᴮ Q.graph

def compare (x y : Q.Coord) : 𝔹 := Q.cmp (decode x) (decode y)

theorem graphAt_iff_cmp (I : Order.Ideal 𝔹) [I.IsPrime] (x y : BVSet.{u,u} 𝔹) :
    graphAt (quotientName I Q.graph) (quotientName I x) (quotientName I y) ↔
      Q.cmp x y ∉ I :=
  (graphAt_iff (ordered_quotient I x y) _).trans (belongs_quotientName I _ _)

theorem cmp_left (y : BVSet.{u,u} 𝔹) : Extensional (fun x => Q.cmp x y) := by
  intro x z
  have h := mem_congr_left (ordered x y) (ordered z y) Q.graph
  rw [bvEq_ordered, bvEq_refl, inf_top_eq] at h
  exact h

theorem cmp_right (x : BVSet.{u,u} 𝔹) : Extensional (fun y => Q.cmp x y) := by
  intro y z
  have h := mem_congr_left (ordered x y) (ordered x z) Q.graph
  rw [bvEq_ordered, bvEq_refl, top_inf_eq] at h
  exact h

theorem top_mem : (Q.greatest ∈ᴮ Q.carrier) = ⊤ := by
  apply top_unique
  exact (forces_iff_prime _ _).mpr fun I _ _ => (Q.top I).1

noncomputable def topCoord : Q.Coord := Classical.choose (code_total Q.top_mem)

theorem topCoord_eq : (decode Q.topCoord =ᴮ Q.greatest) = ⊤ :=
  Classical.choose_spec (code_total Q.top_mem)

theorem realize_coord (I : Order.Ideal 𝔹) [hi : I.IsPrime] (x : Q.Coord) :
    belongs (quotientName I (decode x)) (quotientName I Q.carrier) := by
  rw [belongs_quotientName, show (decode x ∈ᴮ Q.carrier) = ⊤ from x.property]
  exact hi.toIsProper.top_notMem

theorem compare_refl (x : Q.Coord) : Q.compare x x = ⊤ := by
  apply top_unique
  exact (forces_iff_prime _ _).mpr fun I _ _ =>
    (Q.graphAt_iff_cmp I _ _).mp ((Q.order I).1 _ (Q.realize_coord I x))

theorem compare_top (x : Q.Coord) : Q.compare x Q.topCoord = ⊤ := by
  apply top_unique
  apply (forces_iff_prime _ _).mpr
  intro I hi h
  apply (Q.graphAt_iff_cmp I _ _).mp
  have he : quotientName I (decode Q.topCoord) = quotientName I Q.greatest := by
    rw [quotientName_eq, topCoord_eq]
    exact h
  rw [he]
  exact (Q.top I).2 _ (Q.realize_coord I x)

theorem compare_trans (x y z : Q.Coord) :
    Q.compare x y ⊓ Q.compare y z ≤ Q.compare x z := by
  apply (forces_iff_prime _ _).mpr
  intro I hi h
  obtain ⟨hxy, hyz⟩ := (accepted_inf I).mp h
  exact (Q.graphAt_iff_cmp I _ _).mp ((Q.order I).2.2 _ _ _
    ((Q.graphAt_iff_cmp I _ _).mpr hxy) ((Q.graphAt_iff_cmp I _ _).mpr hyz))

/-- Every element of the interpreted iterand is represented by a total
small coordinate code. The code may depend on the prime ideal. -/
theorem coord_surjective (I : Order.Ideal 𝔹) [I.IsPrime] (x : QuotModel I)
    (hx : belongs x (quotientName I Q.carrier)) :
    ∃ c : Q.Coord, quotientName I (decode c) = x := by
  obtain ⟨y, rfl⟩ := quotientName_surjective I x
  obtain ⟨c, _, he, _⟩ := normalize_coordinate
    (p := y ∈ᴮ Q.carrier) (x := y) (show Forces _ _ from le_rfl) Q.top_mem
  exact ⟨c, (quotientName_eq I _ _).mpr fun h => hx (I.lower he h)⟩

/-- Boolean value of the existence of a common extension, with a
set-sized index type. -/
def common (x y : Q.Coord) : 𝔹 := ⨆ w : Q.Coord, Q.compare w x ⊓ Q.compare w y

private theorem witness_extensional (x y : Q.Coord) : Extensional
    (fun w => (w ∈ᴮ Q.carrier) ⊓ (Q.cmp w (decode x) ⊓ Q.cmp w (decode y))) := by
  intro r s
  exact le_inf
    ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (mem_congr_left r s _))
    (le_inf
      ((le_inf inf_le_left ((inf_le_right.trans inf_le_right).trans inf_le_left)).trans
        (Q.cmp_left _ r s))
      ((le_inf inf_le_left ((inf_le_right.trans inf_le_right).trans inf_le_right)).trans
        (Q.cmp_left _ r s)))

/-- The maximum principle is required in the forward direction. A prime
filter alone need not select a member from an infinite join. -/
theorem common_iff (I : Order.Ideal 𝔹) [I.IsPrime] (x y : Q.Coord) :
    Q.common x y ∉ I ↔ ∃ w : QuotModel I, belongs w (quotientName I Q.carrier) ∧
      graphAt (quotientName I Q.graph) w (quotientName I (decode x)) ∧
      graphAt (quotientName I Q.graph) w (quotientName I (decode y)) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_maximum_of_extensional _ (Q.witness_extensional x y)
    have hle : Q.common x y ≤ (w ∈ᴮ Q.carrier) ⊓
        (Q.cmp w (decode x) ⊓ Q.cmp w (decode y)) := by
      exact le_trans (iSup_le fun c => le_iSup_of_le (decode c)
        (le_inf (le_top.trans_eq c.property.symm) le_rfl)) hw.ge
    obtain ⟨ha, hb⟩ := (accepted_inf I).mp (fun he => h (I.lower hle he))
    obtain ⟨hx, hy⟩ := (accepted_inf I).mp hb
    exact ⟨quotientName I w, ha, (Q.graphAt_iff_cmp I _ _).mpr hx,
      (Q.graphAt_iff_cmp I _ _).mpr hy⟩
  · rintro ⟨w, hw, hx, hy⟩
    obtain ⟨c, rfl⟩ := Q.coord_surjective I w hw
    exact fun h => accepted_meet I ((Q.graphAt_iff_cmp I _ _).mp hx)
      ((Q.graphAt_iff_cmp I _ _).mp hy) (I.lower (le_iSup (fun t : Q.Coord => Q.compare t x ⊓ Q.compare t y) c) h)

/-- Failure of a forced comparison yields one positive piece, a code
strengthening the first coordinate there and no possible common extension
with the second there. -/
theorem separate (hs : Q.Separative) {a : 𝔹} (x y : Q.Coord)
    (h : ¬ a ≤ Q.compare x y) :
    ∃ c : Q.Coord, a ⊓ (Q.compare c x ⊓ (Q.common c y)ᶜ) ≠ ⊥ := by
  have h' : ¬ Forces a (Q.compare x y) := h
  rw [forces_iff_prime] at h'
  push Not at h'
  obtain ⟨I, hi, ha, hxy⟩ := h'
  have hn : ¬ graphAt (quotientName I Q.graph) (quotientName I (decode x))
      (quotientName I (decode y)) := fun he => (Q.graphAt_iff_cmp I _ _).mp he hxy
  obtain ⟨z, hz, hzx, hbad⟩ := hs I _ _ (Q.realize_coord I x) (Q.realize_coord I y) hn
  obtain ⟨c, rfl⟩ := Q.coord_surjective I z hz
  have hc : Q.common c y ∈ I := by
    by_contra he
    obtain ⟨w, hw, hwc, hwy⟩ := (Q.common_iff I c y).mp he
    exact hbad w hw hwc hwy
  have hnc : (Q.common c y)ᶜ ∉ I := by
    intro he
    have ht := Order.Ideal.sup_mem hc he
    rw [sup_compl_eq_top] at ht
    exact hi.toIsProper.top_notMem ht
  have hn' := accepted_meet I ha (accepted_meet I ((Q.graphAt_iff_cmp I _ _).mp hzx) hnc)
  exact ⟨c, fun he => hn' (he.symm ▸ I.bot_mem)⟩

end Iterand

end Michael.Iteration
