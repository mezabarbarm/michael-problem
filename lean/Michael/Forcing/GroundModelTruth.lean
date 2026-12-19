module

public import Michael.Forcing.GroundModelCongruence
public import Michael.Forcing.GroundModelTests
public import Michael.Forcing.GroundDensity

/-!
# The extension by a generic over a prescribed ground

The carrier consists of names belonging to the given structure, modulo
equality forced by a condition of the external filter. No recursion on
the external membership relation, or on the ground names, is needed.

For any generic, a standard formula holds exactly when a condition in
the filter forces it. For every externally countable ground, forcing
at p is equivalent to truth for all generics through p.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R p : M} {G : Set M} {n : ℕ}

/-- Failure of forcing gives a strengthening forcing the negation. -/
theorem exists_ground_neg {φ : Code n} {v : Fin n → M} (ho : preorderOn P R)
    (hp : belongs p P) (hf : ¬ groundForces P R φ p v) :
    ∃ q, belongs q P ∧ graphAt R q p ∧ groundForces P R φ.not q v := by
  by_contra h
  apply hf
  apply groundForces.of_dense ho hp
  intro q hq hqp
  by_contra hn
  exact h ⟨q,hq,hqp,groundForces_not_iff.mpr
    ⟨hq,fun r hr hrq h' => hn ⟨r,hr,hrq,h'⟩⟩⟩

/-- The external carrier for the internal class of P-names. -/
abbrev GroundName (P : M) := {x : M // groundName P x}

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : preorderOn P R)

include hg ho

omit [M ⊨ ZFC.theory] in
theorem consistent {φ : Code n} {v : Fin n → M}
    (h : ∃ p ∈ G, groundForces P R φ p v) (hn : ∃ p ∈ G, groundForces P R φ.not p v) :
    False := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg'⟩ := hn
  obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hp hq
  exact (groundForces_not_iff.mp hg').2 r (hg.domain hr) hrq (hf.strengthen ho hrp)

theorem accepts_imp (φ ψ : Code n) (v : Fin n → M) :
    (∃ p ∈ G, groundForces P R (φ.imp ψ) p v) ↔
    ((∃ p ∈ G, groundForces P R φ p v) → (∃ p ∈ G, groundForces P R ψ p v)) := by
  constructor
  · rintro ⟨p,hp,h⟩ ⟨q,hq,hφ⟩
    obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hp hq
    rw [groundForces] at h
    exact ⟨r,hr,h.2 r (hg.domain hr) hrp (hφ.strengthen ho hrq)⟩
  · intro h
    rcases hg.decide ho φ v with hφ | ⟨p,hp,hn⟩
    · obtain ⟨p,hp,hψ⟩ := h hφ
      exact ⟨p,hp,hg.domain hp,fun _ _ hqp _ => hψ.strengthen ho hqp⟩
    · exact ⟨p,hp,hg.domain hp,fun q hq hqp hf =>
        ((groundForces_not_iff.mp hn).2 q hq hqp hf).elim⟩

theorem accepts_all (φ : Code (n+1)) (v : Fin n → M) :
    (∃ p ∈ G, groundForces P R φ.all p v) ↔
    ∀ x, groundName P x → ∃ p ∈ G, groundForces P R φ p (Fin.snoc v x) := by
  constructor
  · rintro ⟨p,hp,h⟩ x hx
    rw [groundForces] at h
    exact ⟨p,hp,h.2 x hx⟩
  · intro h
    rcases hg.decide ho φ.all v with hf | ⟨p,hp,hn⟩
    · exact hf
    have hex : groundForces P R φ.not.ex p v := by
      apply groundForces_ex_iff.mpr
      refine ⟨hg.domain hp,fun q hq hqp => ?_⟩
      have hn' := (groundForces_not_iff.mp hn).2 q hq hqp
      by_contra hbad
      apply hn'
      rw [groundForces]
      refine ⟨hq,fun x hx => ?_⟩
      by_contra hnx
      obtain ⟨r,hr,hrq,hneg⟩ := exists_ground_neg ho hq hnx
      exact hbad ⟨r,hr,hrq,x,hx,hneg⟩
    obtain ⟨r,hr,x,hx,hneg⟩ := hg.witness ho hp hex
    exact (hg.consistent ho (h x hx) ⟨r,hr,hneg⟩).elim

/-- Equality of names detected by the actual filter. -/
def nameSetoid (hg : GroundGeneric P R G) (ho : preorderOn P R) : Setoid (GroundName P) where
  r x y := ∃ p ∈ G, groundForceEq P R p x.val y.val
  iseqv := by
    refine ⟨fun x => ?_,fun {_ _} h => ?_,fun {_ _ _} h₁ h₂ => ?_⟩
    · obtain ⟨p,hp⟩ := hg.nonempty
      exact ⟨p,hp,groundForceEq.refl ho (hg.domain hp) x.property⟩
    · obtain ⟨p,hp,he⟩ := h
      exact ⟨p,hp,he.symm⟩
    · obtain ⟨p,hp,he⟩ := h₁
      obtain ⟨q,hq,hf⟩ := h₂
      obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hp hq
      exact ⟨r,hr,(he.strengthen ho hrp).trans (hf.strengthen ho hrq) ho⟩

/-- The membership structure M[G], prior to the proof of any particular
axiom of set theory in it. -/
def Extension (hg : GroundGeneric P R G) (ho : preorderOn P R) := Quotient (hg.nameSetoid ho)

def interpret (hg : GroundGeneric P R G) (ho : preorderOn P R) (x : GroundName P) :
    hg.Extension ho := Quotient.mk (hg.nameSetoid ho) x

theorem interpret_eq (x y : GroundName P) :
    hg.interpret ho x = hg.interpret ho y ↔ ∃ p ∈ G, groundForceEq P R p x.val y.val :=
  Quotient.eq

theorem interpret_surjective : Function.Surjective (hg.interpret ho) := by
  rintro ⟨x⟩
  exact ⟨x,rfl⟩

private theorem accepts_congr {x y z w : M}
    (hx : ∃ p ∈ G, groundForceEq P R p x z)
    (hy : ∃ p ∈ G, groundForceEq P R p y w)
    (hm : ∃ p ∈ G, groundForceMem P R p x y) :
    ∃ p ∈ G, groundForceMem P R p z w := by
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨q,hq,hf⟩ := hy
  obtain ⟨u,hu,hm⟩ := hm
  obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hp hq
  obtain ⟨s,hs,hsr,hsu⟩ := hg.directed hr hu
  have h₁ := he.strengthen ho (ho.2.2 _ _ _ hsr hrp)
  have h₂ := hf.strengthen ho (ho.2.2 _ _ _ hsr hrq)
  exact ⟨s,hs,((hm.strengthen ho hsu).congr_left h₁ ho).congr_right h₂ ho⟩

def mem (hg : GroundGeneric P R G) (ho : preorderOn P R) (x y : hg.Extension ho) : Prop :=
  Quotient.liftOn₂' x y (fun a b => ∃ p ∈ G, groundForceMem P R p a.val b.val) (by
    intro a b c d hac hbd
    exact propext ⟨hg.accepts_congr ho hac hbd,
      hg.accepts_congr ho ((hg.nameSetoid ho).symm hac) ((hg.nameSetoid ho).symm hbd)⟩)

instance extensionStructure (hg : GroundGeneric P R G) (ho : preorderOn P R) :
    language.Structure (hg.Extension ho) where
  funMap := fun f _ => nomatch f
  RelMap := fun r ts => match r with
    | Relation.mem => hg.mem ho (ts 0) (ts 1)

theorem interpret_mem (x y : GroundName P) :
    belongs (hg.interpret ho x) (hg.interpret ho y) ↔
      ∃ p ∈ G, groundForceMem P R p x.val y.val := Iff.rfl

private theorem term_value (t : language.Term (Empty ⊕ Fin n)) (v : Fin n → GroundName P) :
    t.realize (Sum.elim default (hg.interpret ho ∘ v)) =
      hg.interpret ho (v (groundVariable t)) := by
  cases t with
  | var i =>
    cases i with
    | inl e => exact nomatch e
    | inr _ => rfl
  | func f => exact nomatch f

/-- Truth lemma for every fixed standard formula and every assignment
of ground names. Bound variables range over the entire quotient. -/
theorem truth (φ : Code n) (v : Fin n → GroundName P) :
    φ.Realize default (hg.interpret ho ∘ v) ↔
      ∃ p ∈ G, groundForces P R φ p (Subtype.val ∘ v) := by
  induction φ with
  | falsum =>
      exact ⟨fun h => h.elim,fun ⟨_,_,h⟩ => h⟩
  | equal x y =>
      rw [BoundedFormula.Realize,term_value,term_value,interpret_eq]
      rfl
  | rel r ts =>
      cases r
      change belongs (M := hg.Extension ho) ((ts 0).realize _) ((ts 1).realize _) ↔ _
      rw [term_value,term_value,interpret_mem]
      rfl
  | imp φ ψ ihφ ihψ =>
      rw [BoundedFormula.realize_imp, ihφ, ihψ, hg.accepts_imp ho]
  | all φ ih =>
      rw [BoundedFormula.realize_all,hg.accepts_all ho]
      constructor
      · intro h x hx
        let y : GroundName P := ⟨x,hx⟩
        have he := (ih (Fin.snoc v y)).mp (by rw [Fin.comp_snoc]; exact h _)
        rw [Fin.comp_snoc] at he
        exact he
      · intro h z
        obtain ⟨x,rfl⟩ := hg.interpret_surjective ho z
        rw [← Fin.comp_snoc,ih,Fin.comp_snoc]
        exact h _ x.property

theorem sentence_truth (φ : language.Sentence) :
    (hg.Extension ho ⊨ φ) ↔ ∃ p ∈ G, groundForces P R φ p default := by
  have h := hg.truth ho φ default
  rw [Unique.eq_default (hg.interpret ho ∘ (default : Fin 0 → GroundName P)),
    Unique.eq_default (Subtype.val ∘ (default : Fin 0 → GroundName P))] at h
  exact h

end GroundGeneric

/-- The forcing theorem over every countable model, including externally
ill-founded models. Generic existence through each condition is proved
by Rasiowa–Sikorski on the internal dense sets. -/
theorem groundForces_iff_generics [Countable M] (ho : preorderOn P R) (hp : belongs p P)
    (φ : Code n) (v : Fin n → GroundName P) :
    groundForces P R φ p (Subtype.val ∘ v) ↔
    ∀ (G : Set M) (hg : GroundGeneric P R G), p ∈ G →
      φ.Realize default (hg.interpret ho ∘ v) := by
  constructor
  · exact fun h _ hg hp' => (hg.truth ho φ v).mpr ⟨p,hp',h⟩
  · intro h
    by_contra hn
    obtain ⟨q,hq,hqp,hneg⟩ := exists_ground_neg ho hp hn
    obtain ⟨G,hgq,hg⟩ := exists_groundGeneric ho hq
    exact hg.consistent ho ((hg.truth ho φ v).mp (h G hg (hg.upward hgq hqp))) ⟨q,hgq,hneg⟩

end Michael.Internal
