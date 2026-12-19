module

public import Michael.Forcing.GroundModelFoundation
public import Michael.Forcing.GroundNameOperations
import all BooleanValuedAnalysis.FirstOrder.Soundness
import all BooleanValuedAnalysis.SetTheory.ZF.SeparationSchema

/-!
# Separation in a generic extension

The defining formula is translated to forcing in the ground language.
The extension of that predicate on the name pool times the forcing is
an actual set in the ground model. The membership equation for its
value follows from the truth lemma.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

variable {M : Type u} [language.Structure M] {n : ℕ}

/-- Interpret an open formula as a Code with the former parameters first. -/
def groundCode₁ (φ : language.BoundedFormula (Fin n) 1) : Code (n+1) :=
  _root_.FirstOrder.Language.BoundedFormula.relabel (n := n+1)
    (β := Empty) (Sum.elim (fun i => Sum.inr i.castSucc) (fun _ => Sum.inr (Fin.last n)))
    φ.toFormula

theorem realize_groundCode₁ (φ : language.BoundedFormula (Fin n) 1) (v : Fin n → M) (x : M) :
    (groundCode₁ φ).Realize default (Fin.snoc v x) ↔ φ.Realize v (fun _ => x) := by
  unfold groundCode₁
  rw [BoundedFormula.realize_relabel]
  simp only [Subsingleton.elim (_ ∘ (Fin.natAdd (n+1) : Fin 0 → Fin (n+1))) default]
  rw [← Formula.Realize, BoundedFormula.realize_toFormula]
  apply Iff.of_eq
  congr 1 <;> funext i <;> simp

/-- Add the set parameter A immediately before the variable x. -/
def groundCut (φ : Code (n+1)) : Code (n+2) :=
  belongsF (Fin.last (n+1)) (Fin.last n).castSucc ⊓ φ.liftAt 1 n

theorem realize_groundCut (φ : Code (n+1)) (v : Fin n → M) (A x : M) :
    (groundCut φ).Realize default (Fin.snoc (Fin.snoc v A) x) ↔
      belongs x A ∧ φ.Realize default (Fin.snoc v x) := by
  rw [groundCut, BoundedFormula.realize_inf, realize_belongs, Fin.snoc_last,
    Fin.snoc_castSucc, Fin.snoc_last, BoundedFormula.realize_liftAt (Nat.le_succ n)]
  refine and_congr_right fun _ => Iff.of_eq ?_
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [show Fin.castAdd 1 j.castSucc = j.castSucc.castSucc from Fin.ext rfl, j.isLt]

theorem ground_close {φ : language.Formula (Fin n)}
    (h : ∀ v : Fin n → M, φ.Realize v) :
    M ⊨ BooleanValued.FirstOrder.Formula.universalClosure φ := by
  change (_root_.FirstOrder.Language.BoundedFormula.relabel
    (β := Empty) (n := n) Sum.inr φ).alls.Realize (default : Empty → M)
  exact BoundedFormula.realize_alls.mpr fun v => (Formula.realize_relabel_sumInr φ).mpr (h v)

theorem separation_axiom_of_sets (φ : language.BoundedFormula (Fin n) 1)
    (h : ∀ (v : Fin n → M) (A : M), ∃ D, ∀ x, belongs x D ↔
      belongs x A ∧ φ.Realize v (fun _ => x)) :
    M ⊨ ZF.separationAxiom φ := by
  apply ground_close
  intro v
  unfold ZF.separationInstance
  rw [Formula.Realize]
  apply BoundedFormula.realize_all.mpr
  intro A
  obtain ⟨D,hD⟩ := h v A
  apply BoundedFormula.realize_ex.mpr
  refine ⟨D,BoundedFormula.realize_all.mpr fun x => ?_⟩
  apply BoundedFormula.realize_iff.mpr
  rw [BoundedFormula.realize_inf,BoundedFormula.realize_liftAt (Nat.zero_le 1)]
  have he : Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M) A) D) x ∘
      (fun i : Fin 1 => if i.val < 0 then Fin.castAdd 2 i else i.addNat 2) =
        (fun _ => x) := by
    funext i
    fin_cases i
    rfl
  rw [he]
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
  exact hd.trans ((hD x).trans (and_congr_left' ha.symm))

variable [M ⊨ ZFC.theory] {P R U : M} {G : Set M}

/-- Representation of a predicate on U by a name with entries in U × P. -/
private theorem forcing_cut_name (hu : namePool U P) (R : M) (φ : Code (n+1)) (v : Fin n → M) :
    ∃ y, groundName P y ∧ ∀ z s, graphAt y z s ↔ belongs z U ∧ belongs s P ∧
      groundForces P R φ s (Fin.snoc v z) := by
  let w : Fin (n+2) → M := Fin.snoc (Fin.snoc v P) R
  let b : Fin (n+1) → Fin (n+4) := Fin.snoc
    (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) (Fin.last (n+2)).castSucc
  obtain ⟨y,hy,h⟩ := ground_relation_name hu (groundForcesF φ
    (Fin.last n).castSucc.castSucc.castSucc (Fin.last (n+1)).castSucc.castSucc
    (Fin.last (n+3)) b) w
  refine ⟨y,hy,fun z s => ?_⟩
  have hv : Fin.snoc (Fin.snoc w z) s ∘ b = Fin.snoc v z := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k <;>
      simp only [b,w,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]
  rw [h z s, realize_groundForces, hv]
  simp only [w, Fin.snoc_castSucc, Fin.snoc_last]

namespace GroundGeneric

variable (hg : GroundGeneric P R G) (ho : preorderOn P R)
include hg ho

theorem pool_cut (hu : namePool U P) (φ : Code (n+1)) (v : Fin n → hg.Extension ho) :
    ∃ y : GroundName P, (∀ z s, graphAt y.val z s → belongs z U) ∧
      ∀ u, belongs u (hg.interpret ho y) ↔
        (∃ z : GroundName P, belongs z.val U ∧ u = hg.interpret ho z) ∧
          φ.Realize default (Fin.snoc v u) := by
  choose w hw using fun i => hg.interpret_surjective ho (v i)
  have hv : hg.interpret ho ∘ w = v := funext hw
  obtain ⟨y,hy,h⟩ := forcing_cut_name hu R φ (Subtype.val ∘ w)
  refine ⟨⟨y,hy⟩,fun z s hz => ((h z s).mp hz).1,fun u => ?_⟩
  rw [hg.belongs_iff_entry ho]
  have htruth (z : GroundName P) := hg.truth ho φ (Fin.snoc w z)
  simp only [Fin.comp_snoc,hv] at htruth
  constructor
  · rintro ⟨s,hs,z,hz,rfl⟩
    obtain ⟨hzU,_,hf⟩ := (h z s).mp hz
    let t : GroundName P := ⟨z,hy.child hz⟩
    exact ⟨⟨t,hzU,rfl⟩,(htruth t).mpr ⟨s,hs,hf⟩⟩
  · rintro ⟨⟨z,hzU,rfl⟩,hf⟩
    obtain ⟨s,hs,hf'⟩ := (htruth z).mp hf
    exact ⟨s,hs,z.val,(h _ _).mpr ⟨hzU,hg.domain hs,hf'⟩,rfl⟩

theorem separate (A : hg.Extension ho) (φ : Code (n+1)) (v : Fin n → hg.Extension ho) :
    ∃ D, ∀ x, belongs x D ↔ belongs x A ∧ φ.Realize default (Fin.snoc v x) := by
  obtain ⟨a,rfl⟩ := hg.interpret_surjective ho A
  obtain ⟨U,ha,hu⟩ := a.property
  obtain ⟨y,_,hy⟩ := hg.pool_cut ho hu (groundCut φ) (Fin.snoc v (hg.interpret ho a))
  refine ⟨hg.interpret ho y,fun x => ?_⟩
  rw [hy,realize_groundCut]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨s,_,z,hz,rfl⟩ := (hg.belongs_iff_entry ho x a).mp h.1
  exact ⟨⟨z,a.property.child hz⟩,hu.child_mem ha hz,rfl⟩

theorem separation_axiom (φ : language.BoundedFormula (Fin n) 1) :
    hg.Extension ho ⊨ ZF.separationAxiom φ := by
  apply separation_axiom_of_sets
  intro v A
  obtain ⟨D,hD⟩ := hg.separate ho A (groundCode₁ φ) v
  exact ⟨D,fun x => (hD x).trans (and_congr_right fun _ => realize_groundCode₁ φ v x)⟩

end GroundGeneric
end Michael.Internal
