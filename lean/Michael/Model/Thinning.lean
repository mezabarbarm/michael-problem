module

public import Michael.Reflection

/-! Pressing down countable supports in omega two. -/

@[expose] public section

open Set Cardinal Order

namespace Michael.Model

local instance : IsRegularCardinalOrder Kappa := ⟨by
  rw [cof_kappa]
  exact (Ordinal.type_toType _).le⟩

local instance : NoMaxOrder Kappa := ⟨fun i => by
  obtain ⟨j,hj⟩ := countableBounds_kappa {i} (countable_singleton i)
  exact ⟨j,hj i rfl⟩⟩

theorem normal_cof_Iio {α β : Type} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : IsNormal f) {a : α} (ha : IsSuccLimit a) :
    Order.cof (Iio (f a)) = Order.cof (Iio a) := by
  let g : Iio a → Iio (f a) := fun x => ⟨f x.val,hf.strictMono x.property⟩
  have hg : StrictMono g := fun _ _ h => hf.strictMono h
  apply (cof_congr_of_strictMono hg ?_).symm
  intro y
  obtain ⟨x,hx,hyx⟩ := (hf.lt_iff_exists_lt ha).mp y.property
  exact ⟨g ⟨x,hx⟩,mem_range_self _,hyx.le⟩

theorem boundsBelow_isSuccLimit {δ : Kappa} (h : CountableBoundsBelow δ) :
    IsSuccLimit δ := by
  refine ⟨not_isMin_iff.mpr h.nonempty,?_⟩
  intro i hi
  obtain ⟨j,hj,hij⟩ := h.above hi.lt
  exact hj.not_ge (hi.ge_of_gt hij)

/-- The points of cofinality omega one form a stationary subset of omega two. -/
theorem stationary_cof_omegaOne :
    IsStationary {δ : Kappa | Order.cof (Iio δ) = ℵ₁} := by
  have hlt : (ℵ₁ : Cardinal.{0}).ord < Ordinal.type (α := Kappa) (· < ·) := by
    rw [Ordinal.type_toType]
    exact Cardinal.ord_lt_ord.mpr (lt_succ _)
  let μ : Kappa := Ordinal.enum (· < ·) ⟨(ℵ₁ : Cardinal.{0}).ord,hlt⟩
  have hμ : Order.cof (Iio μ) = ℵ₁ := by
    rw [Order.cof_Iio]
    dsimp only [μ]
    rw [Ordinal.typein_enum]
    exact isRegular_aleph_one.cof_ord
  have hlim : IsSuccLimit μ := boundsBelow_isSuccLimit (countableBoundsBelow_of_cof hμ)
  intro C hC
  let f : Kappa → Kappa := Subtype.val ∘ Order.enum C hC.isCofinal
  refine ⟨f μ,?_,(Order.enum C hC.isCofinal μ).property⟩
  exact (normal_cof_Iio hC.isNormal_enum hlim).trans hμ

/-- On a stationary set, all intersections with the index are below
one fixed bound. No continuum hypothesis is used in this step. -/
theorem support_pressing_down (A : Kappa → Set Kappa) (hc : ∀ i,(A i).Countable) :
    ∃ β : Kappa, ∃ U : Set Kappa, IsStationary U ∧
      ∀ η ∈ U,β < η ∧ A η ∩ Iio η ⊆ Iio β := by
  let S := {η : Kappa | Order.cof (Iio η) = ℵ₁}
  obtain ⟨d,_⟩ := countableBounds_kappa ∅ countable_empty
  have hx : ∀ η : Kappa,∃ b : Kappa,η ∈ S → b < η ∧ A η ∩ Iio η ⊆ Iio b := by
    intro η
    by_cases hη : η ∈ S
    · obtain ⟨b,hb,hbound⟩ := countableBoundsBelow_of_cof hη
        (A η ∩ Iio η) ((hc η).mono inter_subset_left) (fun _ h => h.2)
      exact ⟨b,fun _ => ⟨hb,hbound⟩⟩
    · exact ⟨d,fun h => (hη h).elim⟩
  choose f hf using hx
  have hcf : Order.cof Kappa ≠ ℵ₀ := by
    rw [cof_kappa]
    exact ne_of_gt (aleph0_lt_aleph_one.trans_le (le_succ _))
  obtain ⟨β,hβ⟩ := exists_isStationary_preimage_singleton hcf
    stationary_cof_omegaOne (fun η hη => (hf η hη).1)
  refine ⟨β,S ∩ f ⁻¹' {β},hβ,?_⟩
  intro η hη
  have he : f η = β := hη.2
  simpa only [he] using hf η hη.1

/-- A stationary family has a stationary fiber under any map with at
most aleph-one values. -/
theorem stationary_fiber {T : Type} (ht : #T ≤ ℵ₁)
    {U : Set Kappa} (hU : IsStationary U) (c : Kappa → T) :
    ∃ t : T,IsStationary (U ∩ c ⁻¹' {t}) := by
  have hcf : Order.cof Kappa ≠ ℵ₀ := by
    rw [cof_kappa]
    exact ne_of_gt (aleph0_lt_aleph_one.trans_le (le_succ _))
  have hsmall : Cardinal.lift.{0} #T < Cardinal.lift.{0} (Order.cof Kappa) := by
    simpa only [Cardinal.lift_id,cof_kappa] using ht.trans_lt (lt_succ ℵ₁)
  apply (isStationary_iUnion_iff hcf hsmall).mp
  have he : (⋃ t : T,U ∩ c ⁻¹' {t}) = U := by
    ext η
    simp
  rwa [he]

/-- The pair required in the chain-condition proof. The common part
of its two supports is below a fixed cut, and their codes at that cut
coincide. The cardinal bound on codes is the separate CH input. -/
theorem twin_pair (A : Kappa → Set Kappa) (hc : ∀ i,(A i).Countable)
    {T : Kappa → Type} (ht : ∀ β,#(T β) ≤ ℵ₁) (code : ∀ β,Kappa → T β) :
    ∃ β i j : Kappa,i ≠ j ∧ A i ∩ A j ⊆ Iio β ∧ code β i = code β j := by
  obtain ⟨β,U,hU,hbound⟩ := support_pressing_down A hc
  obtain ⟨t,hts⟩ := stationary_fiber (ht β) hU (code β)
  obtain ⟨i,hi⟩ := hts.nonempty
  obtain ⟨b,hb⟩ := countableBounds_kappa (A i) (hc i)
  obtain ⟨d,hd⟩ := exists_gt (max i b)
  obtain ⟨j,hj,hdj⟩ := hts.isCofinal d
  have hij : i < j := (le_max_left i b).trans_lt (hd.trans_le hdj)
  have hbj : b < j := (le_max_right i b).trans_lt (hd.trans_le hdj)
  refine ⟨β,i,j,ne_of_lt hij,?_,?_⟩
  · intro ξ hξ
    exact (hbound j hj.1).2 ⟨hξ.2,(hb ξ hξ.1).trans hbj⟩
  · exact hi.2.trans hj.2.symm

end Michael.Model
