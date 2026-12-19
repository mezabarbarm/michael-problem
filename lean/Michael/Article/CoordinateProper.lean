module
public import Michael.Article.Closure

/-! # The countable-model test at a fixed coordinate
The operations at i are allowed to depend on i. The parameters for a
condition or a dense set of the iterand are represented by total names
and by sections of dense sets, respectively. Over a master prefix, a
choice from W is a condition of the countable model in the extension.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

def CoordinateProper (S : System.{0,0} ι) (i : ι) : Prop :=
  ∃ F : SkolemOps (Condition S),
    ∀ (M : Set (Condition S)) (E : Set (Set (Condition S))), M.Countable → E.Countable →
    SkolemClosed F M E →
    ∀ q : Condition S, q.support ⊆ Iio i →
    (∀ D ∈ E, External.Dense D → Hit q (Iio i) (D ∩ M)) →
    ∀ W ∈ E, Hit q (Iio i) (W ∩ M) →
    ∃ x : S.C i, MeetsAt i q x (W ∩ M) ∧
      ∀ D ∈ E, External.Dense D → MeetsAt i q x (D ∩ M)

namespace Tag
variable (f : ι → SkolemOps (Condition S))

theorem indices (p : Condition S) :
    ∃ g : ℕ → Tag S, ∀ i ∈ p.support, ∃ n, g n = ix i := by
  obtain ⟨g,hg⟩ := Set.Countable.exists_surjective
    (show (insert (pt p) (ix '' p.support)).Nonempty from ⟨_,mem_insert _ _⟩)
    ((p.small.image ix).insert _)
  refine ⟨fun n => (g n).val,?_⟩
  intro i hi
  obtain ⟨n,hn⟩ := hg ⟨ix i,mem_insert_of_mem _ (mem_image_of_mem _ hi)⟩
  exact ⟨n,congrArg Subtype.val hn⟩

def point : Tag S → Option (Condition S)
  | pt p => some p
  | _ => none

def family : Tag S → Option (Set (Condition S))
  | sub D => some D
  | _ => none

def pick (D : Set (Condition S)) (P : Condition S → Prop) : Condition S :=
  if h : ∃ x ∈ D, P x then h.choose else ⊤

theorem pick_spec {D : Set (Condition S)} {P : Condition S → Prop}
    (h : ∃ x ∈ D, P x) : pick D P ∈ D ∧ P (pick D P) := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

def operations : SkolemOps (Tag S) := fun n l _ => match l with
  | [] => sub univ
  | [pt p] => (indices p).choose n
  | [pt p,pt _] => sub {p}
  | [sub D] => pt (pick D fun _ => True)
  | [ix i,sub W,sub D] => sub (Challenge i W D)
  | [ix i,sub W,sub D,sub _] => sub (Response i W D)
  | [ix i,sub W,sub D,pt p] => pt (pick (Response i W D) fun v => p ≤ v.cut (Iio i))
  | [ix i,sub W,pt v] => pt (pick W fun w => Select i W v w)
  | ix i :: ix _ :: t => pt (f i n (t.filterMap point) (t.filterMap family))
  | _ => pt ⊤

variable {U : Set (Tag S)}
abbrev pts (U : Set (Tag S)) := pt ⁻¹' U
abbrev sets (U : Set (Tag S)) := sub ⁻¹' U
abbrev ids (U : Set (Tag S)) := ix ⁻¹' U

theorem localized (hu : SkolemClosed (operations f) U ∅) (i : ι) (hi : i ∈ ids U) :
    SkolemClosed (f i) (pts U) (sets U) := by
  intro n p d hp hd
  let l := p.map (pt : Condition S → Tag S) ++ d.map sub
  have h := hu n (ix i :: ix i :: l) [] (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hi
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hi
    rcases List.mem_append.mp hy with hy|hy
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact hp _ hx
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact hd _ hx) (by simp)
  change pt (f i n (l.filterMap point) (l.filterMap family)) ∈ U at h
  have a (l : List (Condition S)) : (l.map (pt : Condition S → Tag S)).filterMap point = l := by
    induction l with
    | nil => rfl
    | cons x _ ih => exact congrArg (List.cons x) ih
  have b (l : List (Set (Condition S))) : (l.map (sub : Set (Condition S) → Tag S)).filterMap point = [] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have c (l : List (Condition S)) : (l.map (pt : Condition S → Tag S)).filterMap family = [] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have e (l : List (Set (Condition S))) : (l.map (sub : Set (Condition S) → Tag S)).filterMap family = l := by
    induction l with
    | nil => rfl
    | cons x _ ih => exact congrArg (List.cons x) ih
  have ep : l.filterMap point = p := by unfold l; rw [List.filterMap_append,a,b,List.append_nil]
  have ed : l.filterMap family = d := by unfold l; rw [List.filterMap_append,c,e,List.nil_append]
  rw [ep,ed] at h
  exact h

end Tag
end Michael.Article.Advance
end
