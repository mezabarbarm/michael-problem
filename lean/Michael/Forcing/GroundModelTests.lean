module

public import Michael.Forcing.GroundModel
public import Michael.Forcing.GroundFormula

/-!
# Generic decisions and witnesses in a prescribed structure

A predicate may be used as a test only after a Separation instance puts
its extension on P in the ground structure. In particular the quantifier
witness test uses all names of the structure and its internal forcing.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R p : M} {G : Set M} {n : ℕ}

/-- The generic filter meets a ground set or contains a condition with no
strengthening in that set. This also works for a set which is not dense. -/
theorem GroundGeneric.meet_or_avoid (hg : GroundGeneric P R G)
    (ho : preorderOn P R) (S : M) :
    (∃ p ∈ G, belongs p S) ∨ (∃ p ∈ G, ∀ q, graphAt R q p → ¬ belongs q S) := by
  obtain ⟨D,hD⟩ := ground_separate P
    (belongsF 2 0 ⊔ allQ (impQ (graphAtF 1 3 2) (notQ (belongsF 3 0)))) ![S,R]
  have hd (x : M) : belongs x D ↔ belongs x P ∧
      (belongs x S ∨ ∀ y, graphAt R y x → ¬ belongs y S) := by
    have hx := hD x
    simp only [allQ, impQ, notQ, BoundedFormula.realize_sup, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_belongs, realize_graphAt] at hx
    exact hx
  have dense : groundDense P R D := by
    refine ⟨fun x hx => ((hd x).mp hx).1, fun x hx => ?_⟩
    by_cases h : ∃ y, graphAt R y x ∧ belongs y S
    · obtain ⟨y,hy,hys⟩ := h
      exact ⟨y,(hd y).mpr ⟨(ho.2.1 _ _ hy).1,.inl hys⟩,hy⟩
    · exact ⟨x,(hd x).mpr ⟨hx,.inr (fun y hy hys => h ⟨y,hy,hys⟩)⟩,ho.1 x hx⟩
  obtain ⟨x,hg',hx⟩ := hg.meet D dense
  exact ((hd x).mp hx).2.imp (fun h => ⟨x,hg',h⟩) (fun h => ⟨x,hg',h⟩)

/-- A dense test below a member of G is met, provided its extension on P
is represented by a ground set. -/
theorem GroundGeneric.local_meet (hg : GroundGeneric P R G) (ho : preorderOn P R)
    (hp : p ∈ G) (S : M)
    (h : ∀ q, belongs q P → graphAt R q p → ∃ r, graphAt R r q ∧ belongs r S) :
    ∃ r ∈ G, belongs r S := by
  rcases hg.meet_or_avoid ho S with hS | ⟨q,hq,hn⟩
  · exact hS
  obtain ⟨u,hu,hup,huq⟩ := hg.directed hp hq
  obtain ⟨r,hru,hr⟩ := h u (hg.domain hu) hup
  exact (hn r (ho.2.2 r u q hru huq) hr).elim

/-- The set of conditions forcing a fixed formula for fixed parameters
belongs to the ground model. -/
theorem ground_forcing_set (P R : M) (φ : Code n) (v : Fin n → M) :
    ∃ S, ∀ p, belongs p S ↔ belongs p P ∧ groundForces P R φ p v := by
  let w : Fin (n+2) → M := Fin.snoc (Fin.snoc v P) R
  let b : Fin n → Fin (n+3) := fun i => i.castSucc.castSucc.castSucc
  obtain ⟨S,hS⟩ := ground_separate P (groundForcesF φ (Fin.last n).castSucc.castSucc
    (Fin.last (n+1)).castSucc (Fin.last (n+2)) b) w
  refine ⟨S,fun p => ?_⟩
  have hv : Fin.snoc w p ∘ b = v := by
    funext i
    simp only [b, w, Function.comp_apply, Fin.snoc_castSucc]
  rw [hS p, realize_groundForces, hv]
  simp only [w,Fin.snoc_last,Fin.snoc_castSucc]

/-- Every fixed formula is decided in the generic filter. -/
theorem GroundGeneric.decide (hg : GroundGeneric P R G) (ho : preorderOn P R)
    (φ : Code n) (v : Fin n → M) :
    (∃ p ∈ G, groundForces P R φ p v) ∨ (∃ p ∈ G, groundForces P R φ.not p v) := by
  obtain ⟨S,hS⟩ := ground_forcing_set P R φ v
  rcases hg.meet_or_avoid ho S with ⟨p,hp,hs⟩ | ⟨p,hp,hn⟩
  · exact .inl ⟨p,hp,((hS p).mp hs).2⟩
  · exact .inr ⟨p,hp,groundForces_not_iff.mpr ⟨hg.domain hp, fun q hq hqp hf =>
      hn q hqp ((hS q).mpr ⟨hq,hf⟩)⟩⟩

/-- The actual witness set, with one more variable for the name chosen
by the condition. Neither an external family of sets nor a choice of
witnesses in M is assumed. -/
theorem ground_witness_set (P R : M) (φ : Code (n+1)) (v : Fin n → M) :
    ∃ S, ∀ p, belongs p S ↔ belongs p P ∧
      ∃ x, groundName P x ∧ groundForces P R φ p (Fin.snoc v x) := by
  let w : Fin (n+2) → M := Fin.snoc (Fin.snoc v P) R
  let b : Fin (n+1) → Fin (n+4) := Fin.snoc
    (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) (Fin.last (n+3))
  let i := (Fin.last n).castSucc.castSucc.castSucc
  obtain ⟨S,hS⟩ := ground_separate P (exQ (groundNameF i (Fin.last (n+3)) ⊓
    groundForcesF φ i (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc b)) w
  refine ⟨S,fun p => ?_⟩
  rw [hS p, BoundedFormula.realize_ex]
  refine and_congr_right fun _ => exists_congr fun x => ?_
  have hv : Fin.snoc (Fin.snoc w p) x ∘ b = Fin.snoc v x := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k <;>
      simp only [b,w,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  rw [BoundedFormula.realize_inf, realize_groundName, realize_groundForces, hv]
  simp only [i,w,Fin.snoc_last,Fin.snoc_castSucc]

/-- A forced existential has a witness among the ground names at a
condition in the generic. -/
theorem GroundGeneric.witness (hg : GroundGeneric P R G) (ho : preorderOn P R)
    (hp : p ∈ G) {φ : Code (n+1)} {v : Fin n → M}
    (hf : groundForces P R φ.ex p v) :
    ∃ r ∈ G, ∃ x, groundName P x ∧ groundForces P R φ r (Fin.snoc v x) := by
  obtain ⟨S,hS⟩ := ground_witness_set P R φ v
  have h : ∀ q, belongs q P → graphAt R q p → ∃ r, graphAt R r q ∧ belongs r S := by
    intro q hq hqp
    obtain ⟨r,hr,hrq,hw⟩ := (groundForces_ex_iff.mp hf).2 q hq hqp
    exact ⟨r,hrq,(hS r).mpr ⟨hr,hw⟩⟩
  obtain ⟨r,hr,hs⟩ := hg.local_meet ho hp S h
  exact ⟨r,hr,((hS r).mp hs).2⟩

end Michael.Internal
