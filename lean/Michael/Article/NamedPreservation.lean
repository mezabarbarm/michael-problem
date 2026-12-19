module
public import Michael.Article.NamedHull

/-! # Countable-support preservation from proper names -/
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
variable {R : Presentation S}

theorem collect (proper : ∀ i, ProperName (R.iterand i)) : ProperIterands S := by
  choose F hF using proper
  obtain ⟨G,hG⟩ := Tag.flatten (operations R F)
  refine ⟨G,?_⟩
  intro M E hm he hme _
  let U := Tag.ClosedHull (operations R F) M E
  have hc : U.Countable := Tag.small _ hm he
  have hu : SkolemClosed (operations R F) U ∅ := Tag.closed _
  obtain ⟨H,hm',he',hi⟩ := Tag.countable_model hc (basic R F hu)
  have e : H.M = M := hm'.trans (Subset.antisymm (fun p hp => hG M E hme p hp)
    (fun p hp => Tag.contains _ (Or.inl ⟨p,hp,rfl⟩)))
  refine ⟨H,e,fun D hd => ?_,?_⟩
  · rw [he']
    exact Tag.contains _ (Or.inr ⟨D,hd,rfl⟩)
  intro i hii q hq W hw hit
  have test (D) (hD : D ∈ H.E) (hd : External.Dense D) : Hit q (Iio i) (D ∩ H.M) := by
    obtain ⟨n,rfl⟩ := H.allDense _ hD hd
    exact H.pre_hit.mp (hq.2 n)
  have hi' : i ∈ Tag.ids U := hi ▸ hii
  have dec : Decisions R i H.M H.E := by rw [hm',he']; exact decisions R i F hu hi'
  have clo : Closed (R.iterand i) (F i) (names R i H.M) (sets R i H.E) := by
    rw [hm',he']
    exact closed_names R i F hu hi'
  have ha : pick (R.iterand i) (sectionName R i W) ∈ names R i H.M := by
    rw [hm']
    exact chosen R i F hu hi' (he' ▸ hw)
  have hs : q.support ⊆ Iio i := fun _ h => (hq.1 h).2
  obtain ⟨x,hx,master⟩ := hF i _ _ (H.conditions.image _) (H.subsets.image _) clo _ ha
  obtain ⟨y,rfl⟩ := R.onto i x
  exact ⟨y,at_stage R i dec hs test hw (covers_request R i hs hit ha hx),
    fun n => at_stage R i dec hs test (H.mem n) (covers_dense R i master (H.mem n) (H.isDense n))⟩

theorem preserve [WellFoundedLT ι] (proper : ∀ i, ProperName (R.iterand i))
    (sep : ∀ i, (R.iterand i).Separative) : Proper (Condition S) :=
  proper_iteration (collect proper) (R.separative sep)

end Michael.Article.Named
end
