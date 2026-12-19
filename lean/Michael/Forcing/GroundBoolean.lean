module

public import Michael.Forcing.GroundModelEmbedding

/-!
# Boolean semantics for the names of a prescribed ground

Take the external regular completion of the preorder of conditions
belonging to M. The carrier of the valued structure is precisely the
type of names in M. Every quantifier in its semantics uses this carrier.
The internal Boolean algebra of M need not be externally complete.
No identification with the full universe of BVSet names is made.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language
open Michael.Forcing Michael.Forcing.Completion

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {P R t : M} {n : ℕ}

/-- The carrier of the given internal preorder, viewed externally. -/
structure GroundCondition (ho : preorderOn P R) where
  val : M
  property : belongs val P

instance {ho : preorderOn P R} : Preorder (GroundCondition ho) where
  le p q := graphAt R p.val q.val
  le_refl p := ho.1 _ p.property
  le_trans p q r := ho.2.2 p.val q.val r.val

/-- The join is taken in an actual external completion. -/
noncomputable def groundRegion (ho : preorderOn P R) (F : M → Prop) :
    Completion (GroundCondition ho) :=
  sSup (value '' {p : GroundCondition ho | F p.val})

/-- A Boolean interpretation of membership whose domain consists
of the internal names, including in externally ill-founded grounds. -/
noncomputable def groundBoolean (ho : preorderOn P R) :
    BooleanValued.FirstOrder.Structure language
      (Completion (GroundCondition ho)) (GroundName P) where
  eqVal x y := groundRegion ho (fun p => groundForceEq P R p x.val y.val)
  funMap f := nomatch f
  relMap r a := match r with
    | Relation.mem => groundRegion ho (fun p => groundForceMem P R p (a 0).val (a 1).val)

private theorem region_le_iff {Q : Type u} [Preorder Q] (a b : Completion Q) :
    a ≤ b ↔ ∀ p : Q, value p ≤ a → value p ≤ b := by
  refine ⟨fun h _ hp => hp.trans h, fun h p hp => ?_⟩
  exact value_le_iff_mem.mp (h p (value_le_iff_mem.mpr hp))

private theorem region_imp_iff {Q : Type u} [Preorder Q] (p : Q) (a b : Completion Q) :
    value p ≤ a ⇨ b ↔ ∀ q ≤ p, value q ≤ a → value q ≤ b := by
  rw [le_himp_iff]
  constructor
  · intro h q hqp hq
    exact (le_inf (value_mono hqp) hq).trans h
  · intro h
    apply (region_le_iff _ _).mpr
    intro q hq
    obtain ⟨hqp,hqa⟩ := le_inf_iff.mp hq
    apply le_iff_dense.mpr
    intro r hrq
    obtain ⟨s,hsr,hsp⟩ := value_le_value.mp hqp r hrq
    exact ⟨s,hsr,h s hsp ((value_mono (hsr.trans hrq)).trans hqa)⟩

variable [M ⊨ ZFC.theory]

theorem groundRegion_forces_iff (ho : preorderOn P R) (p : GroundCondition ho)
    (φ : Code n) (v : Fin n → M) :
    value p ≤ groundRegion ho (fun q => groundForces P R φ q v) ↔
      groundForces P R φ p.val v := by
  have hl : IsLowerSet {q : GroundCondition ho | groundForces P R φ q.val v} :=
    fun {_ _} hq h => groundForces.strengthen h ho hq
  rw [groundRegion, ← denseBelow_iff hl]
  constructor
  · intro h
    apply groundForces.of_dense ho p.property
    intro q hq hqp
    obtain ⟨r,hr,hrq⟩ := h ⟨q,hq⟩ hqp
    exact ⟨r.val,r.property,hrq,hr⟩
  · intro h q hqp
    exact ⟨q,h.strengthen ho hqp,le_rfl⟩

theorem groundBoolean_eq_iff (ho : preorderOn P R) (p : GroundCondition ho)
    (x y : GroundName P) :
    value p ≤ (groundBoolean ho).eqVal x y ↔ groundForceEq P R p.val x.val y.val :=
  groundRegion_forces_iff ho p (sameF (0 : Fin 2) 1) ![x.val,y.val]

theorem groundBoolean_mem_iff (ho : preorderOn P R) (p : GroundCondition ho)
    (a : Fin 2 → GroundName P) :
    value p ≤ (groundBoolean ho).relMap Relation.mem a ↔
      groundForceMem P R p.val (a 0).val (a 1).val :=
  groundRegion_forces_iff ho p (belongsF (0 : Fin 2) 1) ![(a 0).val,(a 1).val]

/-- Equality and membership respect all the laws of a valued structure. -/
theorem groundBoolean_lawful (ho : preorderOn P R) :
    BooleanValued.FirstOrder.LawfulStructure (groundBoolean ho) where
  eq_refl x := Completion.eq_top_iff.mpr fun p =>
    (groundBoolean_eq_iff ho p x x).mpr (groundForceEq.refl ho p.property x.property)
  eq_symm x y := le_antisymm
    ((region_le_iff _ _).mpr fun p h => (groundBoolean_eq_iff ho p y x).mpr
      ((groundBoolean_eq_iff ho p x y).mp h).symm)
    ((region_le_iff _ _).mpr fun p h => (groundBoolean_eq_iff ho p x y).mpr
      ((groundBoolean_eq_iff ho p y x).mp h).symm)
  eq_trans x y z := by
    apply (region_le_iff _ _).mpr
    intro p h
    obtain ⟨hxy,hyz⟩ := le_inf_iff.mp h
    exact (groundBoolean_eq_iff ho p x z).mpr
      (((groundBoolean_eq_iff ho p x y).mp hxy).trans ((groundBoolean_eq_iff ho p y z).mp hyz) ho)
  fun_congr f := nomatch f
  rel_congr r a b := by
    cases r
    apply (region_le_iff _ _).mpr
    intro p h
    obtain ⟨he,hm⟩ := le_inf_iff.mp h
    have heq (i : Fin 2) := (groundBoolean_eq_iff ho p (a i) (b i)).mp (he.trans (iInf_le _ i))
    exact (groundBoolean_mem_iff ho p b).mpr
      ((((groundBoolean_mem_iff ho p a).mp hm).congr_left (heq 0) ho).congr_right (heq 1) ho)

omit [M ⊨ ZFC.theory] in
private theorem term_interpret (ho : preorderOn P R) (v : Fin n → GroundName P)
    (t : language.Term (Empty ⊕ Fin n)) :
    BooleanValued.FirstOrder.Term.realize (groundBoolean ho) (Sum.elim default v) t =
      v (groundVariable t) := by
  cases t with
  | var i =>
      cases i with
      | inl e => exact nomatch e
      | inr i => rfl
  | func f => exact nomatch f

/-- The Boolean value over exactly the names of M agrees with the
first-order forcing translation, at every condition. -/
theorem groundBoolean_truth (ho : preorderOn P R) (p : GroundCondition ho)
    (φ : Code n) (v : Fin n → GroundName P) :
    value p ≤ BooleanValued.FirstOrder.BoundedFormula.truth (groundBoolean ho) φ default v ↔
      groundForces P R φ p.val (Subtype.val ∘ v) := by
  induction φ generalizing p with
  | falsum =>
      rw [BooleanValued.FirstOrder.BoundedFormula.truth_falsum, groundForces]
      exact iff_of_false (fun h => value_ne_bot p (bot_unique h)) id
  | equal x y =>
      rw [BooleanValued.FirstOrder.BoundedFormula.truth_equal, term_interpret, term_interpret,
        groundBoolean_eq_iff]
      rfl
  | rel r ts =>
      rw [BooleanValued.FirstOrder.BoundedFormula.truth_rel]
      cases r
      rw [groundBoolean_mem_iff]
      simp only [term_interpret]
      rfl
  | imp φ ψ ihφ ihψ =>
      rw [BooleanValued.FirstOrder.BoundedFormula.truth_imp, region_imp_iff, groundForces]
      constructor
      · intro h
        refine ⟨p.property,fun q hq hqp hf => ?_⟩
        exact (ihψ ⟨q,hq⟩ v).mp (h ⟨q,hq⟩ hqp ((ihφ ⟨q,hq⟩ v).mpr hf))
      · intro h q hqp hφ
        exact (ihψ q v).mpr (h.2 q.val q.property hqp ((ihφ q v).mp hφ))
  | all φ ih =>
      rw [BooleanValued.FirstOrder.BoundedFormula.truth_all, le_iInf_iff, groundForces]
      constructor
      · intro h
        refine ⟨p.property,fun x hx => ?_⟩
        have hf := (ih p (Fin.snoc v ⟨x,hx⟩)).mp (h ⟨x,hx⟩)
        rw [Fin.comp_snoc] at hf
        exact hf
      · intro h x
        rw [ih, Fin.comp_snoc]
        exact h.2 x.val x.property

/-- Although the completion is external, the lower set of conditions
below any such formula value is represented by a set in M. -/
theorem groundBoolean_internal (ho : preorderOn P R)
    (φ : Code n) (v : Fin n → GroundName P) :
    ∃ D, isSubset D P ∧ ∀ p : GroundCondition ho, belongs p.val D ↔
      value p ≤ BooleanValued.FirstOrder.BoundedFormula.truth (groundBoolean ho) φ default v := by
  obtain ⟨D,hD⟩ := ground_forcing_set P R φ (Subtype.val ∘ v)
  refine ⟨D,fun x hx => ((hD x).mp hx).1,fun p => ?_⟩
  rw [hD, groundBoolean_truth]
  exact and_iff_right p.property

/-- In particular, for an order with a greatest condition, forcing at
that condition means Boolean truth one over the internal names. -/
theorem groundBoolean_top_iff (ho : forcingOrder P R t)
    (φ : Code n) (v : Fin n → GroundName P) :
    BooleanValued.FirstOrder.BoundedFormula.truth (groundBoolean ho.preorder) φ default v = ⊤ ↔
      groundForces P R φ t (Subtype.val ∘ v) := by
  rw [Completion.eq_top_iff]
  constructor
  · exact fun h => (groundBoolean_truth ho.preorder ⟨t,ho.2.2.2.1⟩ φ v).mp (h _)
  · intro h p
    exact (groundBoolean_truth ho.preorder p φ v).mpr
      (h.strengthen ho.preorder (ho.2.2.2.2 p.val p.property))

/-- The two Boolean assertions concerning this prescribed ground.
The carrier here is GroundName P, not the full universe of BVSet names. -/
theorem groundConclusion_iff_boolean (ho : forcingOrder P R t) :
    groundConclusion P R t ↔
      BooleanValued.FirstOrder.Sentence.truth (groundBoolean ho.preorder) noMichaelF = ⊤ ∧
      ∀ κ : M, cardinalSet κ →
        BooleanValued.FirstOrder.BoundedFormula.truth (groundBoolean ho.preorder)
          (cardinalSetF (0 : Fin 1)) default (fun _ => ho.check κ) = ⊤ := by
  have hnm : BooleanValued.FirstOrder.Sentence.truth (groundBoolean ho.preorder) noMichaelF = ⊤ ↔
      groundForces P R noMichaelF t default := by
    unfold BooleanValued.FirstOrder.Sentence.truth BooleanValued.FirstOrder.Formula.truth
    have h := groundBoolean_top_iff ho noMichaelF default
    rw [Unique.eq_default (Subtype.val ∘ (default : Fin 0 → GroundName P))] at h
    convert h using 2
    congr 2
    exact Subsingleton.elim _ _
  unfold groundConclusion
  rw [hnm]
  refine and_congr_right fun _ => forall_congr' fun κ => imp_congr_right fun _ => ?_
  rw [groundBoolean_top_iff ho]
  constructor
  · rintro ⟨a,ha,hf⟩
    rw [ha.unique (ho.checked κ)] at hf
    exact hf
  · exact fun h => ⟨_,ho.checked κ,h⟩

end Michael.Internal
