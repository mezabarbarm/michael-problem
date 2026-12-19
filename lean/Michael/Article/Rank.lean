module
public import Michael.Reflection
public import Michael.Topology

/-! # Definition 1.2 and the compact rank obstruction

The range type is the well order of ordinals below the cardinal. An
IsLUB in that type simultaneously asserts existence of the supremum
and the strict upper bound by the cardinal. Regularity and the size
of the range are ambient hypotheses.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2700000
open Set Cardinal
open scoped Classical
noncomputable section
namespace Michael.Article.Ranks

variable {ι : Type} [LinearOrder ι]

structure Rank (r : B → ι) : Prop where
  mono : ∀ {x y}, LeStar x y → r x ≤ r y
  cofinal : ∀ i, ∃ x, i ≤ r x
  compact : ∀ C : Set B, C.Nonempty → IsCompact C →
    ∃ D ⊆ C, D.Countable ∧ ∃ β, IsLUB (r '' C) β ∧ IsLUB (r '' D) β

/-- Allowing the empty compactum does not change the condition. -/
theorem rank_iff [OrderBot ι] (r : B → ι) :
    Rank r ↔ (∀ x y, LeStar x y → r x ≤ r y) ∧ (∀ i, ∃ x, i ≤ r x) ∧
      ∀ C : Set B, IsCompact C → ∃ β, IsLUB (r '' C) β ∧
        ∃ D ⊆ C, D.Countable ∧ IsLUB (r '' D) β := by
  constructor
  · intro h
    refine ⟨fun _ _ => h.mono,h.cofinal,?_⟩
    intro C hC
    rcases C.eq_empty_or_nonempty with rfl|hn
    · have he : IsLUB (r '' (∅ : Set B)) ⊥ := by
        rw [image_empty]
        exact ⟨fun _ h => h.elim,fun _ _ => bot_le⟩
      exact ⟨_,he,∅,Subset.rfl,countable_empty,he⟩
    obtain ⟨D,hD,hd,β,hβ,hb⟩ := h.compact C hn hC
    exact ⟨β,hβ,D,hD,hd,hb⟩
  · rintro ⟨h,g,t⟩
    refine ⟨fun {x y} => h x y,g,?_⟩
    intro C _ hC
    obtain ⟨β,hβ,D,hD,hd,hb⟩ := t C hC
    exact ⟨D,hD,hd,β,hβ,hb⟩

theorem compact_obstruction {r : B → Kappa} (hr : Rank r) {δ : Kappa}
    (hc : CountableBoundsBelow δ) {T : Set B} (ht : IsCompact T)
    (cof : ∀ i < δ, ∃ y ∈ T, i ≤ r y) (below : ∀ y ∈ T, r y < δ) : False := by
  obtain ⟨i,hi⟩ := hc.nonempty
  obtain ⟨y,hy,_⟩ := cof i hi
  obtain ⟨D,hD,hd,β,hβ,hb⟩ := hr.compact T ⟨y,hy⟩ ht
  obtain ⟨j,hj,h⟩ := hc _ (hd.image r) (by
    rintro _ ⟨x,hx,rfl⟩
    exact below x (hD hx))
  have hbj : β ≤ j := hb.2 (fun _ hu => (h _ hu).le)
  obtain ⟨k,hk,hjk⟩ := hc.above hj
  obtain ⟨z,hz,hkz⟩ := cof k hk
  exact hjk.not_ge (hkz.trans ((hβ.1 (mem_image_of_mem _ hz)).trans hbj))

/-- The stationarity and reflection facts of Section 5, in their final
model interpretation. Old records which restricted graphs occur at δ. -/
structure Stages where
  V : Kappa → Set B
  Old : Kappa → Table → Prop
  inhabited : ∀ δ, id ∈ V δ
  reflection : ∀ H : B → Kappa → Output,
    ∃ C : Set Kappa, IsClub C ∧ ∀ δ ∈ C, Order.cof (Iio δ) = ℵ₁ →
      MapsBelow (V δ) δ H ∧ Old δ (restrictTable (V δ) δ H)

def upperPart (T : Table) (i : Kappa) : Set B :=
  {x | x ∈ Mon ∧ ∃ j v, ((x,j),v) ∈ T ∧ i ≤ v.1}

def OldGaps (V Z : Set B) (a : B) : Prop :=
  ∀ q ∈ V, q ∈ BPlus → ∃ x ∈ Z, G x a q

def FirstCut (s : Stages) (δ : Kappa) : Prop :=
  ∀ a ∈ s.V δ, a ∈ MonPlus → ∃ T : Set B, IsCompact T ∧
    (∀ y ∈ T, ∃ f ∈ s.V δ, LeStar y f) ∧
    ∀ t, s.Old δ t → ∀ i < δ, OldGaps (s.V δ) (upperPart t i) a →
      ∃ x ∈ upperPart t i, ∃ y ∈ T, LeStar x y

def SecondCut (s : Stages) (δ : Kappa) : Prop :=
  ∃ K : Set B, IsCompact K ∧ K ⊆ Mon ∧
    (∀ x ∈ s.V δ, ∃ y ∈ K, LeStar x y) ∧
    ∀ y ∈ K, ∃ a ∈ s.V δ, a ∈ MonPlus ∧ ∀ q ∈ s.V δ, q ∈ BPlus → G y a q

def Frequent (F : Kappa → Prop) : Prop :=
  IsStationary {δ : Kappa | Order.cof (Iio δ) = ℵ₁ ∧ F δ}

end Michael.Article.Ranks
end
