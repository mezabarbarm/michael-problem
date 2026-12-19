module

public import Michael.Iteration.TwinNames
public import Michael.Iteration.Masters
public import Michael.Combinatorics.BooleanEnvelopes
public import Michael.Ordinals

/-!
# Earlier names at limits of uncountable cofinality

For each digit of a name we retain only the decisions in a single
countable master trace. Whenever the conditions in this trace are
supported in an earlier stage, the joins of their projections give
partial partitions there. Extending by a default outside the projected
master yields a total name for a real in that stage.
-/

@[expose] public section

open Set Michael.Forcing Michael.Forcing.Completion
open Michael.First (DigitName extend_digits)

namespace Michael.Iteration

variable {C D : Type} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

noncomputable def mapDigits (j : CompleteLatticeHom C D) (x : DigitName C) :
    DigitName D := ⟨fun i n => j (x.val i n), fun i => (x.property i).hom j⟩

theorem map_agreeDigits (j : CompleteLatticeHom C D) (x y : DigitName C) :
    j (agreeDigits x y) = agreeDigits (mapDigits j x) (mapDigits j y) := by
  simp only [agreeDigits,mapDigits,map_iInf,map_iSup,map_inf]

theorem agreeDigits_trans (x y z : DigitName C) :
    agreeDigits x y ⊓ agreeDigits y z ≤ agreeDigits x z := by
  apply le_iInf
  intro i
  rw [← inf_top_eq (agreeDigits x y ⊓ agreeDigits y z), ← (x.property i).1,inf_iSup_eq]
  apply iSup_le
  intro n
  exact le_iSup_of_le n (le_inf inf_le_right ((le_inf (inf_le_left.trans inf_le_right)
    ((inf_le_inf inf_le_left le_rfl).trans (agreeDigits_left x y i n))).trans
    (agreeDigits_left y z i n)))

variable {P Q : Type} [Preorder P] [Preorder Q]

def digitDense (x : DigitName (Completion P)) (i : ℕ) : Set P :=
  {p | ∃ n, value p ≤ x.val i n}

theorem dense_digitDense (x : DigitName (Completion P)) (i : ℕ) :
    External.Dense (digitDense x i) := by
  intro p
  have h : Forces (value p) (⨆ n, x.val i n) := le_top.trans_eq (x.property i).1.symm
  obtain ⟨q,hq,n,hn⟩ := forces_iSup_iff.mp h p le_rfl
  exact ⟨q,⟨n,hn⟩,hq⟩

theorem digit_master (hp : Proper P) (x : DigitName (Completion P)) (p : P) :
    ∃ q ≤ p, ∃ M : Set P, M.Countable ∧ Master M (range (digitDense x)) q := by
  obtain ⟨F,hF⟩ := hp
  have he := countable_range (digitDense x)
  obtain ⟨M,hm,hc,hcl⟩ := skolemHull F (countable_singleton p) he
  obtain ⟨q,hq,hmq⟩ := hF M _ hc he hcl p (hm (mem_singleton _))
  exact ⟨q,hq,M,hc,hmq⟩

theorem projected_digit_master (π : Projection P Q) (hp : Proper P)
    (x : DigitName (Completion Q)) (p : Q) :
    ∃ q ≤ p, ∃ M : Set Q, M.Countable ∧ Master M (range (digitDense x)) q := by
  obtain ⟨d,rfl⟩ := π.onto p
  obtain ⟨F,hF⟩ := hp
  have he := countable_range (fun i => π ⁻¹' digitDense x i)
  obtain ⟨M,hm,hc,hcl⟩ := skolemHull F (countable_singleton d) he
  obtain ⟨q,hq,hmq⟩ := hF M _ hc he hcl d (hm (mem_singleton _))
  refine ⟨π q,π.mono hq,π '' M,hc.image _,hmq.project π
    (fun _ h => mem_image_of_mem _ h) ?_⟩
  rintro _ ⟨i,rfl⟩
  exact mem_range_self i

/-- The projected partial partitions are disjoint by injectivity of the
complete embedding. Totality holds on the projected master. -/
theorem read_early (π : Projection P Q) (x : DigitName (Completion P))
    {q : P} {M : Set P} (hm : Master M (range (digitDense x)) q)
    (hs : ∀ d ∈ M, π.embedding (value (π d)) = value d) :
    ∃ y : DigitName (Completion Q), value q ≤ agreeDigits x (mapDigits π.embedding y) := by
  let v (i n : ℕ) := ⨆ d : {d : P // d ∈ M ∧ value d ≤ x.val i n}, value (π d.val)
  have hv (i n : ℕ) : π.embedding (v i n) ≤ x.val i n := by
    unfold v
    rw [map_iSup]
    exact iSup_le fun d => (hs d.val d.property.1).trans_le d.property.2
  have ht (i : ℕ) : value (π q) ≤ ⨆ n, v i n := by
    apply π.forces_embedding_iff.mp
    rw [map_iSup]
    apply forces_iSup_iff.mpr
    intro r hr
    obtain ⟨d,⟨⟨n,hn⟩,hd⟩,s,hsr,hsd⟩ := hm _ (mem_range_self i) (dense_digitDense x i) r hr
    refine ⟨s,hsr,n,(value_mono hsd).trans ?_⟩
    apply π.forces_embedding_iff.mpr
    exact le_iSup_of_le (⟨d,hd,hn⟩ : {d : P // d ∈ M ∧ value d ≤ x.val i n}) le_rfl
  have hu (i m n : ℕ) (hne : m ≠ n) : value (π q) ⊓ (v i m ⊓ v i n) = ⊥ := by
    apply π.embedding_injective
    rw [map_inf,map_inf,map_bot]
    exact bot_unique (inf_le_right.trans ((inf_le_inf (hv i m) (hv i n)).trans_eq
      ((x.property i).2 _ _ hne)))
  obtain ⟨y,hy⟩ := extend_digits v ht hu
  refine ⟨y,le_iInf fun i => ?_⟩
  have hq : value q ≤ π.embedding (value (π q)) := π.forces_embedding_iff.mpr le_rfl
  rw [← inf_top_eq (value q), ← ((mapDigits π.embedding y).property i).1,inf_iSup_eq]
  apply iSup_le
  intro n
  refine le_iSup_of_le n (le_inf ?_ inf_le_right)
  change value q ⊓ π.embedding (y.val i n) ≤ x.val i n
  apply (inf_le_inf hq le_rfl).trans
  rw [← map_inf,← hy,map_inf]
  exact inf_le_right.trans (hv i n)

variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

/-- Local form for the final forcing. -/
theorem local_continuity (hcf : CountableBounds ι) (hp : Proper (Condition S))
    (x : DigitName (Completion (Condition S))) (p : Condition S) :
    ∃ q ≤ p, ∃ β : ι, ∃ y : Labels.RealAt S (Iio β),
      value q ≤ agreeDigits x (mapDigits (projection S (IsLowerSet.Iio β)).embedding y) := by
  obtain ⟨q,hq,M,hc,hm⟩ := digit_master hp x p
  obtain ⟨β,hβ⟩ := hcf (⋃ d ∈ M, d.support) (hc.biUnion fun d _ => d.countable_support)
  refine ⟨q,hq,β,read_early _ x hm ?_⟩
  intro d hd
  have hsub : d.support ⊆ Iio β :=
    fun i hi => hβ i (mem_biUnion hd hi)
  rw [embedding_value]
  exact congrArg value (Condition.cut_eq_self hsub)

/-- At an intermediate cut the same conclusion uses only properness of
the full order, by projecting a master for the lifted dense tests. -/
theorem stage_continuity {δ : ι} (hcf : CountableBoundsBelow δ)
    (hp : Proper (Condition S)) (x : Labels.RealAt S (Iio δ)) (p : Stage S (Iio δ)) :
    ∃ q ≤ p, ∃ β : ι, ∃ h : β < δ, ∃ y : Labels.RealAt S (Iio β),
      value q ≤ agreeDigits x
        (mapDigits (restriction S (IsLowerSet.Iio β) (Iio_subset_Iio h.le)).embedding y) := by
  obtain ⟨q,hq,M,hc,hm⟩ := projected_digit_master (projection S (IsLowerSet.Iio δ)) hp x p
  obtain ⟨β,hlt,hβ⟩ := hcf (⋃ d ∈ M, d.val.support)
    (hc.biUnion fun d _ => d.val.countable_support) (by
      intro i hi
      obtain ⟨d,_,hd⟩ := mem_iUnion₂.mp hi
      exact d.property hd)
  refine ⟨q,hq,β,hlt,read_early _ x hm ?_⟩
  intro d hd
  have hsub : d.val.support ⊆ Iio β :=
    fun i hi => hβ i (mem_biUnion hd hi)
  apply (projection S (IsLowerSet.Iio δ)).embedding_injective
  rw [embedding_coherent,embedding_value,embedding_value]
  exact congrArg value (Condition.cut_eq_self hsub)

end Michael.Iteration
