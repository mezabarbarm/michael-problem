module
public import Michael.Article.NamedMaster

/-! # Closing a countable model under the tests for all the iterands -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open BooleanValued BooleanValued.BVSet BooleanValued.SetTheory
open scoped Classical
noncomputable section
namespace Michael.Article.Named
open Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}
variable (R : Presentation S) (i : ι)

open Michael.Article.Advance.Tag

variable (F : ∀ i, Ops (R.iterand i))

def lifted : ι → SkolemOps (Condition S) := fun j n l d =>
  rep R j (F j n (l.map (atName R j)) (d.map (sectionName R j)))

def operations : SkolemOps (Tag S) := fun n l d => match n,l with
  | 0, [ix j, sub D, pt p] => sub (decision R j D (atName R j p))
  | 1, [ix j, sub D, pt p, pt v] =>
    pt (Tag.pick D (Witness R j (pr R j v) (atName R j p)))
  | 2, [ix j, sub D] => pt (rep R j (pick (R.iterand j) (sectionName R j D)))
  | k+3, t => Tag.operations (lifted R F) k t d
  | _, _ => pt ⊤

variable {U : Set (Tag S)}
theorem basic (hu : SkolemClosed (operations R F) U ∅) :
    SkolemClosed (Tag.operations (lifted R F)) U ∅ :=
  fun n l d hl hd => hu (n+3) l d hl hd

theorem decisions (hu : SkolemClosed (operations R F) U ∅) (hi : i ∈ ids U) :
    Decisions R i (pts U) (Tag.sets U) := by
  change ix i ∈ U at hi
  constructor
  · rintro D hD _ ⟨p,hp,rfl⟩
    change sub D ∈ U at hD
    change pt p ∈ U at hp
    exact hu 0 [ix i,sub D,pt p] [] (by simp [hi,hD,hp]) (by simp)
  · rintro D hD _ ⟨p,hp,rfl⟩ v hv yes
    change sub D ∈ U at hD
    change pt p ∈ U at hp
    change pt v ∈ U at hv
    have hw := hu 1 [ix i,sub D,pt p,pt v] [] (by simp [hi,hD,hp,hv]) (by simp)
    obtain ⟨hd,hle⟩ := Tag.pick_spec (D := D)
      (P := Witness R i (pr R i v) (atName R i p)) yes
    exact ⟨_,⟨hd,hw⟩,hle⟩

theorem chosen (hu : SkolemClosed (operations R F) U ∅) (hi : i ∈ ids U)
    {W} (hw : W ∈ Tag.sets U) :
    pick (R.iterand i) (sectionName R i W) ∈ names R i (pts U) := by
  change ix i ∈ U at hi
  change sub W ∈ U at hw
  exact ⟨_,hu 2 [ix i,sub W] [] (by simp [hi,hw]) (by simp),at_rep R i _⟩

theorem prelist {α β : Type*} (f : α → β) {A : Set α} (l : List β)
    (h : ∀ b ∈ l, b ∈ f '' A) :
    ∃ t : List α, (∀ a ∈ t, a ∈ A) ∧ t.map f = l := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons b l ih =>
    obtain ⟨a,ha,rfl⟩ := h b (by simp)
    obtain ⟨t,ht,rfl⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨a::t,by simp [ha]; exact ht,by simp⟩

theorem closed_names (hu : SkolemClosed (operations R F) U ∅) (hi : i ∈ ids U) :
    Closed (R.iterand i) (F i) (names R i (pts U)) (Named.sets R i (Tag.sets U)) := by
  intro n l d hl hd
  obtain ⟨l',hl',rfl⟩ := prelist (atName R i) (A := pts U) l hl
  obtain ⟨d',hd',rfl⟩ := prelist (sectionName R i) (A := Tag.sets U) d hd
  exact ⟨_,Tag.localized (lifted R F) (basic R F hu) i hi n l' d' hl' hd',at_rep R i _⟩

end Michael.Article.Named
end
