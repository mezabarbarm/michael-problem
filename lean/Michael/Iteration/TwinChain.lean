module

public import Michael.Iteration.TwinCode
public import Michael.Model.Thinning
public import Michael.Forcing.ChainCondition

/-!
# The aleph-two chain condition from countable diagrams

The two distinguished initial segments have a common extension below
the master on one side. The remaining supports are disjoint. All
coordinate names are total, so the two tails can be spliced literally.
-/

@[expose] public section

open Set Cardinal Michael.Forcing Michael.Forcing.Completion

namespace Michael.Iteration

theorem compatible_of_common_cut {ι : Type} [LinearOrder ι] {S : System ι}
    {p p' q : Condition S} {J : Set ι} (hl : IsLowerSet J)
    (hdis : p.support ∩ p'.support ⊆ J) (h : q ≤ p.cut J) (h' : q ≤ p'.cut J) :
    Compatible p p' := by
  let t := (p.splice p' p'.support).splice q J
  have hpre (i : ι) (hi : i ∈ J) : prior t.coord i = prior q.coord i :=
    prefix_congr fun _ hji => Condition.splice_mem _ _ (hl hji.le hi)
  refine ⟨t, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ J
    · rw [hpre i hi, show t i = q i from Condition.splice_mem _ _ hi]
      simpa only [Condition.cut_mem _ hi] using h i
    · by_cases hp' : i ∈ p'.support
      · have hp : i ∉ p.support := fun hp => hi (hdis ⟨hp,hp'⟩)
        rw [Condition.outside hp]
        exact S.top _ _ _
      · have he : t i = p i := (Condition.splice_out _ _ hi).trans
          (Condition.splice_out _ _ hp')
        rw [he]
        exact S.refl _ _ _
  · intro i
    by_cases hi : i ∈ J
    · rw [hpre i hi, show t i = q i from Condition.splice_mem _ _ hi]
      simpa only [Condition.cut_mem _ hi] using h' i
    · by_cases hp' : i ∈ p'.support
      · have he : t i = p' i := (Condition.splice_out _ _ hi).trans
          (Condition.splice_mem _ _ hp')
        rw [he]
        exact S.refl _ _ _
      · rw [Condition.outside hp']
        exact S.top _ _ _

namespace Labels

variable {S : System Kappa} {R : Presentation S} {L : Type} (A : Labels R L)

include A

theorem compatible_pair (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : Separative (Condition S)) (hp : Proper (Condition S)) (p : Kappa → Condition S) :
    ∃ i j : Kappa, i ≠ j ∧ Compatible (p i) (p j) := by
  choose q hq f hf hm _ using fun i => A.master_hull hp (p i) countable_empty
  have ht (β : Kappa) : #(Diagram L (Iio β)) ≤ ℵ₁ :=
    (mk_diagram (hL.trans_eq ch.symm) ((mk_Iio_kappa β).trans_eq ch.symm)).trans_eq ch
  obtain ⟨β,i,j,hne,hdis,he⟩ := Model.twin_pair (fun i => (p i).support)
    (fun i => (p i).countable_support) ht (fun β i => A.diagram (Iio β) (f i))
  have heq := A.matching (IsLowerSet.Iio β) hs (hm i) he 0
  rw [hf i,hf j] at heq
  have hi := (hq i).trans ((p i).le_cut (Iio β))
  exact ⟨i,j,hne,compatible_of_common_cut (IsLowerSet.Iio β) hdis hi
    ((heq (q i) le_rfl).mp hi)⟩

theorem chain_condition (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : Separative (Condition S)) (hp : Proper (Condition S)) :
    ChainCondition (Condition S) (Order.succ ℵ₁) := by
  intro X hx
  by_contra! h
  obtain ⟨f⟩ := show Nonempty (Kappa ↪ X) from mk_kappa.trans_le h
  obtain ⟨i,j,hne,hc⟩ := A.compatible_pair ch hL hs hp (fun i => (f i).val)
  exact hx (f i).property (f j).property (fun he => hne (f.injective (Subtype.ext he))) hc

end Labels
end Michael.Iteration
