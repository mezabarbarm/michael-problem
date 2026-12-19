module
public import Michael.Article.CoordinateProper

/-! # Building all the hulls from the separate coordinate hypotheses -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

namespace Tag
variable {f : ι → SkolemOps (Condition S)} {U : Set (Tag S)}

theorem countable_model (hc : U.Countable) (hu : SkolemClosed (operations f) U ∅) :
    ∃ H : Hull S, H.M = pts U ∧ H.E = sets U ∧ H.I = ids U := by
  have he : (sets U).Countable := hc.preimage (fun _ _ e => Tag.sub.inj e)
  have ht : (univ : Set (Condition S)) ∈ sets U := hu 0 [] [] (by simp) (by simp)
  let D := {Z ∈ sets U | External.Dense Z}
  have hn : D.Nonempty := ⟨univ,ht,fun p => ⟨p,mem_univ _,le_rfl⟩⟩
  obtain ⟨g,hg⟩ := Set.Countable.exists_surjective hn (he.mono (fun _ h => h.1))
  let dense (n : ℕ) := (g n).val
  have hd (n) : sub (dense n) ∈ U := (g n).property.1
  have obs (l : List (Tag S)) (h : ∀ t ∈ l, t ∈ U) := hu 0 l [] h (by simp)
  refine ⟨{ M := pts U, E := sets U, I := ids U
            small := hc.preimage (fun _ _ e => Tag.ix.inj e)
            conditions := hc.preimage (fun _ _ e => Tag.pt.inj e)
            subsets := he, support := ?_, singleton := ?_, dense := dense
            mem := hd, isDense := fun n => (g n).property.2
            allDense := ?_, meet := ?_, challenge := ?_, response := ?_, resolve := ?_, choose := ?_ },
          rfl,rfl,rfl⟩
  · intro p hp i hi
    obtain ⟨n,hn⟩ := (indices p).choose_spec i hi
    have h := hu n [pt p] [] (by simp; exact hp) (by simp)
    change (indices p).choose n ∈ U at h
    rw [hn] at h
    exact h
  · intro p hp
    exact obs [pt p,pt p] (by simp; exact hp)
  · intro Z hZ hd'
    obtain ⟨n,hn⟩ := hg ⟨Z,hZ,hd'⟩
    exact ⟨n,congrArg Subtype.val hn⟩
  · intro n
    obtain ⟨v,hv,_⟩ := (g n).property.2 ⊤
    have h : ∃ p ∈ dense n, True := ⟨v,hv,trivial⟩
    exact ⟨_,(pick_spec h).1,obs [sub (dense n)] (by simp [hd])⟩
  · intro i hi W hw n
    change ix i ∈ U at hi
    change sub W ∈ U at hw
    exact obs [ix i,sub W,sub (dense n)] (by simp [hi,hw,hd])
  · intro i hi W hw n
    change ix i ∈ U at hi
    change sub W ∈ U at hw
    exact obs [ix i,sub W,sub (dense n),sub (dense n)] (by simp [hi,hw,hd])
  · intro i hi W hw n p hp h
    change ix i ∈ U at hi
    change sub W ∈ U at hw
    change pt p ∈ U at hp
    exact ⟨_,⟨(pick_spec h).1,obs [ix i,sub W,sub (dense n),pt p] (by simp [hi,hw,hp,hd])⟩,
      (pick_spec h).2⟩
  · intro i hi W hw v hv h
    change ix i ∈ U at hi
    change sub W ∈ U at hw
    change pt v ∈ U at hv
    exact ⟨_,⟨(pick_spec h).1,obs [ix i,sub W,pt v] (by simp [hi,hw,hv])⟩,(pick_spec h).2⟩

end Tag

theorem collect (prop : ∀ i, CoordinateProper S i) : ProperIterands S := by
  choose f hf using prop
  obtain ⟨G,hG⟩ := Tag.flatten (Tag.operations f)
  refine ⟨G,?_⟩
  intro M E hm he hme _
  let U := Tag.ClosedHull (Tag.operations f) M E
  have hc : U.Countable := Tag.small _ hm he
  have hu : SkolemClosed (Tag.operations f) U ∅ := Tag.closed _
  obtain ⟨H,hm',he',hi⟩ := Tag.countable_model hc hu
  have e : H.M = M := hm'.trans (Subset.antisymm (fun p hp => hG M E hme p hp)
    (fun p hp => Tag.contains _ (Or.inl ⟨p,hp,rfl⟩)))
  refine ⟨H,e,fun D hd => ?_,?_⟩
  · rw [he']
    exact Tag.contains _ (Or.inr ⟨D,hd,rfl⟩)
  intro i hii q hq W hw hit
  have clos : SkolemClosed (f i) H.M H.E := by
    rw [hm',he']
    exact Tag.localized f hu i (hi ▸ hii)
  have test (D) (hD : D ∈ H.E) (hd : External.Dense D) : Hit q (Iio i) (D ∩ H.M) := by
    obtain ⟨n,rfl⟩ := H.allDense _ hD hd
    exact H.pre_hit.mp (hq.2 n)
  obtain ⟨x,hx,h⟩ := hf i H.M H.E H.conditions H.subsets clos q (fun _ h => (hq.1 h).2)
    test W hw hit
  exact ⟨x,hx,fun n => h _ (H.mem n) (H.isDense n)⟩

theorem proper_of_coordinates [WellFoundedLT ι] (prop : ∀ i, CoordinateProper S i)
    (sep : Separative (Condition S)) : Proper (Condition S) :=
  proper_iteration (collect prop) sep

end Michael.Article.Advance
end
