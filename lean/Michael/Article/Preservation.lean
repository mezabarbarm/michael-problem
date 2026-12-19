module
public import Michael.Article.OneCoordinate

/-! # Countable-support preservation in the local master formulation

The hypothesis is on the coordinate names in countable hulls. It is
separate from the conclusion that the forcing of entire sequences
admits master conditions. No restriction on the length is needed.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

/-- Countable models for the single-stage master tests are selected
by closure under a fixed family of finitary operations. -/
def ProperIterands (S : System.{0,0} ι) : Prop :=
  ∃ F : SkolemOps (Condition S), ∀ (M : Set (Condition S)) (E : Set (Set (Condition S))), M.Countable → E.Countable →
    SkolemClosed F M E → M.Nonempty → ∃ H : Hull S, H.M = M ∧ E ⊆ H.E ∧ H.OneStep

theorem Hull.master [WellFoundedLT ι] {H : Hull S} (one : H.OneStep)
    (sep : Separative (Condition S)) {p : Condition S} (hp : p ∈ H.M) :
    ∃ q ≤ p, Master H.M H.E q := by
  have lift := Data.lift_all H.selection (H.successors one) sep
  have empty (w : Condition S) : w.cut ∅ = ⊤ :=
    Condition.ext fun _ => w.cut_out (by simp)
  have init : H.data.Good ∅ ⊤ := by
    refine ⟨by simp,?_⟩
    intro n r _
    obtain ⟨w,hw⟩ := H.data.nonempty n
    exact ⟨w,hw,r,le_rfl,le_top.trans_eq (empty w).symm⟩
  have req : {p} ∈ H.data.requests := by
    refine ⟨{p},H.singleton p hp,?_⟩
    exact (inter_eq_self_of_subset_left (singleton_subset_iff.mpr hp)).symm
  have ht : Hit (⊤ : Condition S) ∅ {p} :=
    fun r _ => ⟨p,rfl,r,le_rfl,le_top.trans_eq (empty p).symm⟩
  obtain ⟨q,hq,_,hit⟩ := lift ∅ (empty_subset _) ⟨empty_subset _,by simp⟩ ⊤ init _ req ht
  have le : q ≤ p := by
    by_contra hn
    obtain ⟨r,hr,h⟩ := sep q p hn
    obtain ⟨w,hw,hw'⟩ := hit r hr
    obtain rfl := mem_singleton_iff.mp hw
    rw [Condition.cut_eq_self (J := H.data.I) (H.support _ hp)] at hw'
    exact h hw'
  refine ⟨q,le,?_⟩
  intro D hD hd r hr
  obtain ⟨n,rfl⟩ := H.allDense _ hD hd
  obtain ⟨w,hw,h⟩ := hq.2 n r hr
  exact ⟨w,hw,by rwa [Condition.cut_eq_self (J := H.data.I) (H.support w hw.2)] at h⟩

theorem proper_iteration [WellFoundedLT ι] (single : ProperIterands S)
    (sep : Separative (Condition S)) : Proper (Condition S) := by
  obtain ⟨F,hF⟩ := single
  refine ⟨F,?_⟩
  intro M E hm he h p hp
  obtain ⟨H,rfl,hE,one⟩ := hF M E hm he h ⟨p,hp⟩
  obtain ⟨q,hq,master⟩ := Hull.master one sep hp
  exact ⟨q,hq,fun D hD => master D (hE hD)⟩

end Michael.Article.Advance
end
