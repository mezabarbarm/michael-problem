module
public import Michael.Article.Preservation
public import Michael.Forcing.Skolem

/-! # Flattening countable closure operations to the two sorts of Proper

A condition in a generated structure depends on finitely many
parameters. Enumerating the generated conditions for each pair of
finite lists gives a single family of Skolem functions. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

inductive Tag (S : System.{0,0} ι) where
  | pt (p : Condition S)
  | sub (D : Set (Condition S))
  | ix (i : ι)

namespace Tag
variable (F : SkolemOps (Tag S))

def ClosedHull (M : Set (Condition S)) (E : Set (Set (Condition S))) : Set (Tag S) :=
  {x | ∀ U : Set (Tag S), pt '' M ∪ sub '' E ⊆ U → SkolemClosed F U ∅ → x ∈ U}

variable {M M' : Set (Condition S)} {E E' : Set (Set (Condition S))}

theorem contains : pt '' M ∪ sub '' E ⊆ ClosedHull F M E := fun _ h _ hu _ => hu h

theorem closed : SkolemClosed F (ClosedHull F M E) ∅ := by
  intro n l d hl hd U hu h
  exact h n l d (fun x hx => hl x hx U hu h) hd

theorem small (hm : M.Countable) (he : E.Countable) : (ClosedHull F M E).Countable := by
  obtain ⟨U,hu,hc,h⟩ := skolemHull F ((hm.image pt).union (he.image sub)) countable_empty
  exact hc.mono (fun _ hx => hx U hu h)

theorem enlarge (hm : M ⊆ M') (he : E ⊆ E') : ClosedHull F M E ⊆ ClosedHull F M' E' :=
  fun _ hx U hu h => hx U ((union_subset_union (image_mono hm) (image_mono he)).trans hu) h

def SomeParams (M : Set (Condition S)) (E : Set (Set (Condition S))) (x : Tag S) : Prop :=
  ∃ l : List (Condition S), ∃ d : List (Set (Condition S)),
    (∀ p ∈ l, p ∈ M) ∧ (∀ D ∈ d, D ∈ E) ∧ x ∈ ClosedHull F {p | p ∈ l} {D | D ∈ d}

theorem finite_list (a : List (Tag S)) (ha : ∀ x ∈ a, SomeParams F M E x) :
    ∃ l : List (Condition S), ∃ d : List (Set (Condition S)),
      (∀ p ∈ l, p ∈ M) ∧ (∀ D ∈ d, D ∈ E) ∧
        ∀ x ∈ a, x ∈ ClosedHull F {p | p ∈ l} {D | D ∈ d} := by
  induction a with
  | nil => exact ⟨[],[],by simp⟩
  | cons x a ih =>
    obtain ⟨l,d,hl,hd,hx⟩ := ha x List.mem_cons_self
    obtain ⟨l',d',hl',hd',ht⟩ := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
    refine ⟨l++l',d++d',fun p hp => (List.mem_append.mp hp).elim (hl p) (hl' p),
      fun D hD => (List.mem_append.mp hD).elim (hd D) (hd' D),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact enlarge F (fun _ h => List.mem_append.mpr (Or.inl h))
        (fun _ h => List.mem_append.mpr (Or.inl h)) hx
    · exact enlarge F (fun _ h => List.mem_append.mpr (Or.inr h))
        (fun _ h => List.mem_append.mpr (Or.inr h)) (ht y h)

theorem finite_support {x : Tag S} (h : x ∈ ClosedHull F M E) : SomeParams F M E x := by
  apply h {z | SomeParams F M E z}
  · rintro _ (⟨p,hp,rfl⟩|⟨D,hD,rfl⟩)
    · exact ⟨[p],[],by simpa using hp,by simp,contains F (Or.inl ⟨p,List.mem_cons_self,rfl⟩)⟩
    · exact ⟨[],[D],by simp,by simpa using hD,contains F (Or.inr ⟨D,List.mem_cons_self,rfl⟩)⟩
  · intro n a t ha ht
    obtain ⟨l,d,hl,hd,hall⟩ := finite_list F a ha
    exact ⟨l,d,hl,hd,closed F n a t hall ht⟩

theorem flatten :
    ∃ G : SkolemOps (Condition S), ∀ (M : Set (Condition S)) (E : Set (Set (Condition S))),
      SkolemClosed G M E → ∀ p, pt p ∈ ClosedHull F M E → p ∈ M := by
  have supply (l : List (Condition S)) (d : List (Set (Condition S))) :
      ∃ f : ℕ → Condition S, ∀ p, pt p ∈ ClosedHull F {p | p ∈ l} {D | D ∈ d} → ∃ n, f n = p := by
    have h := small F l.finite_toSet.countable d.finite_toSet.countable
    let A := pt ⁻¹' ClosedHull F {p | p ∈ l} {D | D ∈ d}
    have ha : A.Countable := h.preimage (fun _ _ e => Tag.pt.inj e)
    obtain ⟨g,hg⟩ := Set.Countable.exists_surjective
      (show (insert ⊤ A).Nonempty from ⟨⊤,mem_insert _ _⟩) (ha.insert _)
    refine ⟨fun n => (g n).val,?_⟩
    intro p hp
    obtain ⟨n,hn⟩ := hg ⟨p,mem_insert_of_mem _ hp⟩
    exact ⟨n,congrArg Subtype.val hn⟩
  choose f hf using supply
  refine ⟨fun n l d => f l d n,?_⟩
  intro M E h p hp
  obtain ⟨l,d,hl,hd,he⟩ := finite_support F hp
  obtain ⟨n,rfl⟩ := hf l d p he
  exact h n l d hl hd

end Tag
end Michael.Article.Advance
end
