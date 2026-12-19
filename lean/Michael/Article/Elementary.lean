module
public import Michael.Article.TwinsGeneric
public import Michael.Ordinals
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.Tactic.FinCases

/-! # Countable elementary submodels in the iteration language

The structure has four sorts. It names the two orders on indices and
labels, the support and the decision relation. Its Skolem functions
enumerate countable sets and give the test sets and their witnesses.
The countable language is independent of the size of the iteration.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Set Order Michael.Forcing Michael.Iteration
open scoped Classical
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
noncomputable section
namespace Michael.Article.Twins.Models
variable {ι : Type} [LinearOrder ι] {S : System ι} {R : Presentation S}
  {A : Labels R OmegaOne}

inductive Object (A : Labels R OmegaOne) where
  | idx (i : ι)
  | labelObj (b : OmegaOne)
  | condition (p : Condition S)
  | family (D : Set (Condition S))

inductive Op : ℕ → Type where
  | support (n : ℕ) : Op 1
  | smaller (n : ℕ) : Op 1
  | test : Op 2
  | witness : Op 3

inductive Relation : ℕ → Type where
  | isIndex : Relation 1
  | isCode : Relation 1
  | isCondition : Relation 1
  | indexLE : Relation 2
  | codeLE : Relation 2
  | support : Relation 2
  | decides : Relation 4

def lang : Language := ⟨Op,Relation⟩

open Object

theorem listing {X : Type} (F : X → Object A) (s : Set X) (h : s.Countable) :
    ∃ g : ℕ → Object A, ∀ x ∈ s, ∃ n, g n = F x := by
  obtain ⟨g,hg⟩ := Set.Countable.exists_surjective
    (show (insert (family ∅) (F '' s)).Nonempty from ⟨_,mem_insert _ _⟩)
    ((h.image F).insert _)
  refine ⟨fun n => (g n).val,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := hg ⟨F x,mem_insert_of_mem _ (mem_image_of_mem _ hx)⟩
  exact ⟨n,congrArg Subtype.val hn⟩

def operate : {n : ℕ} → Op n → (Fin n → Object A) → Object A
  | _, .support n, v => match v 0 with
    | .condition p => (listing idx p.support p.small).choose n
    | _ => family ∅
  | _, .smaller n, v => match v 0 with
    | .labelObj b => (listing labelObj (Iio b) (countable_Iio_omegaOne b)).choose n
    | _ => family ∅
  | _, .test, v => match v 0, v 1 with
    | .idx i, .condition p => family (A.test i p)
    | _, _ => family ∅
  | _, .witness, v => match v 0, v 1, v 2 with
    | .idx i, .condition p, .condition d =>
      if h : ∃ b, A.Decides i p d b then labelObj h.choose else family ∅
    | _, _, _ => family ∅

def relate : {n : ℕ} → Relation n → (Fin n → Object A) → Prop
  | _, .isIndex, v => ∃ i, idx i = v 0
  | _, .isCode, v => ∃ b, labelObj b = v 0
  | _, .isCondition, v => ∃ p, condition p = v 0
  | _, .indexLE, v => match v 0, v 1 with
    | .idx i, .idx j => i ≤ j
    | _, _ => False
  | _, .codeLE, v => match v 0, v 1 with
    | .labelObj i, .labelObj j => i ≤ j
    | _, _ => False
  | _, .support, v => match v 0, v 1 with
    | .idx i, .condition p => i ∈ p.support
    | _, _ => False
  | _, .decides, v => match v 0, v 1, v 2, v 3 with
    | .idx i, .condition p, .condition d, .labelObj b => A.Decides i p d b
    | _, _, _, _ => False

instance : lang.Structure (Object A) where
  funMap := @operate _ _ _ _ A
  RelMap := @relate _ _ _ _ A

abbrev Model (A : Labels R OmegaOne) := lang.ElementarySubstructure (Object A)

def trace (M : Model A) (hc : (M : Set (Object A)).Countable) : Trace A where
  indices := {i | idx i ∈ M}
  codes := {b | labelObj b ∈ M}
  poset := {p | condition p ∈ M}
  dense := {D | family D ∈ M}
  countable := hc.preimage (show Function.Injective (condition : Condition S → Object A)
    from fun _ _ h => Object.condition.inj h)
  lower := by
    intro b a hab hb
    rcases hab.eq_or_lt with rfl|hlt
    · exact hb
    obtain ⟨n,he⟩ := (listing (labelObj : OmegaOne → Object A) (Iio b)
      (countable_Iio_omegaOne b)).choose_spec a hlt
    have h := M.toSubstructure.fun_mem (Op.smaller n) (fun _ => labelObj b) (fun _ => hb)
    change (listing (labelObj : OmegaOne → Object A) _ (countable_Iio_omegaOne b)).choose n ∈ M at h
    rw [he] at h
    exact h
  supports := by
    intro p hp i hi
    obtain ⟨n,he⟩ := (listing (idx : ι → Object A) p.support p.small).choose_spec i hi
    have h := M.toSubstructure.fun_mem (Op.support n) (fun _ => condition p) (fun _ => hp)
    change (listing (idx : ι → Object A) p.support p.small).choose n ∈ M at h
    rw [he] at h
    exact h
  tests := by
    intro i hi p hp
    exact M.toSubstructure.fun_mem Op.test ![idx i,condition p] (by
      intro j
      fin_cases j
      · exact hi
      · exact hp)
  witness := by
    intro i hi p hp d hd h
    have he : ∃ b, A.Decides i p d b := h
    refine ⟨he.choose,?_,he.choose_spec⟩
    have hm := M.toSubstructure.fun_mem Op.witness ![idx i,condition p,condition d] (by
      intro j
      fin_cases j
      · exact hi
      · exact hp
      · exact hd)
    change (if g : ∃ b, A.Decides i p d b then labelObj g.choose else family ∅) ∈ M at hm
    rw [dif_pos he] at hm
    exact hm

end Michael.Article.Twins.Models
end
