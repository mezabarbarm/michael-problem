module

public import Michael.Forcing.GroundAtoms
public import Michael.Forcing.External
import all BooleanValuedAnalysis.FirstOrder.Soundness
import all BooleanValuedAnalysis.SetTheory.ZF.SeparationSchema
import all BooleanValuedAnalysis.SetTheory.ZF.BasicAxioms
import all BooleanValuedAnalysis.SetTheory.ZF.Foundation

/-!
# Generic filters over prescribed membership structures

A filter is external, while the dense sets are elements of the prescribed
model. External countability suffices for the existence theorem. For any
model of the object theory, Separation makes every definable test internal.
Neither argument uses external well-foundedness of the membership relation.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ} {P R p q : M}

/-- Density as computed by the ground model. -/
def groundDense (P R D : M) : Prop :=
  isSubset D P ∧ ∀ p, belongs p P → ∃ q, belongs q D ∧ graphAt R q p

/-- An external filter on the internal order meeting all internal dense sets. -/
structure GroundGeneric (P R : M) (G : Set M) : Prop where
  domain : ∀ {p}, p ∈ G → belongs p P
  nonempty : G.Nonempty
  upward : ∀ {p q}, p ∈ G → graphAt R p q → q ∈ G
  directed : ∀ {p q}, p ∈ G → q ∈ G → ∃ r ∈ G, graphAt R r p ∧ graphAt R r q
  meet : ∀ D, groundDense P R D → ∃ p ∈ G, belongs p D

/-- Every prescribed condition extends to a filter generic over the whole
countable structure. The family enumerated here includes every ground set. -/
theorem exists_groundGeneric [Countable M] (ho : preorderOn P R) (hp : belongs p P) :
    ∃ G : Set M, p ∈ G ∧ GroundGeneric P R G := by
  let C := {x : M // belongs x P}
  let : Preorder C :=
    { le := fun x y => graphAt R x.val y.val
      le_refl := fun x => ho.1 x.val x.property
      le_trans := fun x y z => ho.2.2 x.val y.val z.val }
  let sets : M → Set C := fun D => {x | belongs x.val D}
  obtain ⟨F,hpF,hF⟩ := Forcing.External.exists_generic (⟨p,hp⟩ : C)
    (Set.countable_range sets)
  refine ⟨Subtype.val '' (F : Set C), ⟨⟨p,hp⟩,hpF,rfl⟩, ?_⟩
  refine ⟨?_, F.nonempty.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ y ⟨x,hx,rfl⟩ hxy
    exact ⟨⟨y,(ho.2.1 _ _ hxy).2⟩,Order.PFilter.mem_of_le hxy hx,rfl⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hzx,hzy⟩ := F.directed x hx y hy
    exact ⟨z.val,⟨z,hz,rfl⟩,hzx,hzy⟩
  · intro D hd
    have hd' : Forcing.External.Dense (sets D) := by
      intro x
      obtain ⟨y,hy,hyx⟩ := hd.2 _ x.property
      exact ⟨⟨y,hd.1 y hy⟩,hy,hyx⟩
    obtain ⟨x,hx,hg⟩ := hF (sets D) ⟨D,rfl⟩ hd'
    exact ⟨x.val,⟨x,hg,rfl⟩,hx⟩

/-- Classical semantics for BVA's universal closure of a schema instance. -/
theorem ground_universalClosure (φ : language.Formula (Fin n))
    (h : M ⊨ BooleanValued.FirstOrder.Formula.universalClosure φ)
    (v : Fin n → M) : φ.Realize v := by
  change (_root_.FirstOrder.Language.BoundedFormula.relabel
    (β := Empty) (n := n) Sum.inr φ).alls.Realize (default : Empty → M) at h
  exact (Formula.realize_relabel_sumInr φ).mp (BoundedFormula.realize_alls.mp h v)

variable [hz : M ⊨ ZFC.theory]

/-- Instantiate the actual Separation schema in a ground structure. -/
theorem ground_separation (A : M) (φ : language.BoundedFormula (Fin n) 1)
    (v : Fin n → M) :
    ∃ D, ∀ x, belongs x D ↔ belongs x A ∧ φ.Realize v (fun _ => x) := by
  have h := hz.realize_of_mem (ZF.separationAxiom φ) (ZFC.IsAxiom.zf (.separation φ))
  have hs := ground_universalClosure (ZF.separationInstance φ) h v
  unfold ZF.separationInstance at hs
  rw [Formula.Realize] at hs
  have hs := BoundedFormula.realize_all.mp hs
  obtain ⟨D,hD⟩ := BoundedFormula.realize_ex.mp (hs A)
  refine ⟨D, fun x => ?_⟩
  have hx := BoundedFormula.realize_all.mp hD x
  have hx := BoundedFormula.realize_iff.mp hx
  rw [BoundedFormula.realize_inf,
    BoundedFormula.realize_liftAt (Nat.zero_le 1)] at hx
  have he : Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M) A) D) x ∘
      (fun i : Fin 1 => if i.val < 0 then Fin.castAdd 2 i else i.addNat 2) =
        (fun _ => x) := by
    funext i
    fin_cases i
    rfl
  rw [he] at hx
  have hm (i j : Fin 3) (w : Fin 3 → M) :
      (BooleanValued.SetTheory.BoundedFormula.mem (α := Fin n)
        (.var (.inr i)) (.var (.inr j))).Realize v w ↔ belongs (w i) (w j) := by
    change Structure.RelMap (L := language) Relation.mem
      (fun k => (![Term.var (.inr i), Term.var (.inr j)] k).realize (Sum.elim v w)) ↔ _
    unfold belongs
    apply Iff.of_eq
    congr 1
    funext k
    fin_cases k <;> rfl
  let w : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M) A) D) x
  have hd := hm (Fin.last 2) (Fin.last 1).castSucc w
  have ha := hm (Fin.last 2) (Fin.last 0).castSucc.castSucc w
  exact hd.symm.trans (hx.trans (and_congr_left' ha))

/-- The parameters of a Code are the initial coordinates, and the last
coordinate ranges over the set to which Separation is applied. -/
theorem ground_separate (A : M) (φ : Code (n+1)) (v : Fin n → M) :
    ∃ D, ∀ x, belongs x D ↔ belongs x A ∧ φ.Realize default (Fin.snoc v x) := by
  let f : Empty ⊕ Fin (n+1) → Fin n ⊕ Fin 1 :=
    Sum.elim Empty.elim (Fin.lastCases (.inr 0) Sum.inl)
  obtain ⟨D,hD⟩ := ground_separation A
    (_root_.FirstOrder.Language.BoundedFormula.relabel (n := 1) f φ.toFormula) v
  refine ⟨D, fun x => ?_⟩
  rw [hD x, BoundedFormula.realize_relabel]
  simp only [Subsingleton.elim (_ ∘ (Fin.natAdd 1 : Fin 0 → Fin 1)) default]
  rw [← Formula.Realize, BoundedFormula.realize_toFormula]
  refine and_congr_right fun _ => ?_
  apply Iff.of_eq
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [Function.comp_apply, f, Sum.elim_inr, Fin.lastCases_last,
        Fin.lastCases_castSucc, Sum.elim_inl, Fin.snoc_last, Fin.snoc_castSucc]

theorem ground_union (A : M) : ∃ D, ∀ x, belongs x D ↔ ∃ y, belongs y A ∧ belongs x y := by
  have h := hz.realize_of_mem ZF.union (ZFC.IsAxiom.zf .union)
  change (allQ (exQ (allQ (iffQ (belongsF (Fin.last 2) (Fin.last 1).castSucc)
    (exQ (belongsF (Fin.last 3) (Fin.last 0).castSucc.castSucc.castSucc ⊓
      belongsF (Fin.last 2).castSucc (Fin.last 3))))))).Realize
        (default : Empty → M) (default : Fin 0 → M) at h
  simp only [allQ, exQ, iffQ, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_belongs,
    Fin.snoc_last, Fin.snoc_castSucc] at h
  exact h A

theorem ground_union₂ (A B : M) : ∃ D, ∀ x, belongs x D ↔ belongs x A ∨ belongs x B := by
  obtain ⟨p,hp⟩ := doubleton_exists A B
  obtain ⟨D,hD⟩ := ground_union p
  refine ⟨D,fun x => (hD x).trans ?_⟩
  constructor
  · rintro ⟨y,hy,hx⟩
    rcases (hp y).mp hy with rfl | rfl
    · exact .inl hx
    · exact .inr hx
  · exact fun h => h.elim (fun hx => ⟨A,(hp A).mpr (.inl rfl),hx⟩)
      (fun hx => ⟨B,(hp B).mpr (.inr rfl),hx⟩)

/-- Foundation applied to one specified internal set. -/
theorem ground_minimal {A : M} (hA : ∃ x, belongs x A) :
    ∃ x, belongs x A ∧ ∀ y, belongs y x → ¬ belongs y A := by
  have h := hz.realize_of_mem ZF.foundation (ZFC.IsAxiom.zf .foundation)
  change (allQ (impQ (exQ (belongsF (Fin.last 1) (Fin.last 0).castSucc))
    (exQ (belongsF (Fin.last 1) (Fin.last 0).castSucc ⊓
      allQ (impQ (belongsF (Fin.last 2) (Fin.last 1).castSucc)
        (notQ (belongsF (Fin.last 2) (Fin.last 0).castSucc.castSucc))))))).Realize
        (default : Empty → M) (default : Fin 0 → M) at h
  simp only [allQ, exQ, impQ, notQ, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_inf,
    realize_belongs, Fin.snoc_last, Fin.snoc_castSucc] at h
  exact h A hA

end Michael.Internal
