module
public import Michael.Article.Localization

/-! # Restricting names for ordinal and real outputs
Each column may return both sorts at once. A function with only one
output sort can use any fixed value of the unused sort.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3600000
open Set Cardinal Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open Michael.First (DigitName)
open scoped Classical
noncomputable section
namespace Michael.Article.IterationFacts
variable {S : System.{0,0} Kappa}

theorem restrict_partition {X Y : Type} (β : Kappa)
    (v : X → Algebra S) (h : Partition v) (f : Y → X) (hf : Function.Injective f)
    (hs : ∀ x, v x ≠ ⊥ → x ∈ range f)
    (he : ∀ y, Early β (v (f y))) :
    ∃ w : Y → At S β, Partition w ∧ ∀ y, emb S β (w y) = v (f y) := by
  have h' (y : Y) : ∃ b, emb S β b = v (f y) := he y
  choose w hw using h'
  have hi : Function.Injective (emb S β) := (projection S _).embedding_injective
  refine ⟨w,⟨hi ?_,?_⟩,hw⟩
  · rw [map_iSup,map_top]
    apply top_unique
    rw [← h.1]
    apply iSup_le
    intro x
    by_cases e : v x = ⊥
    · exact e.le.trans bot_le
    obtain ⟨y,rfl⟩ := hs x e
    exact le_iSup_of_le y (hw y).ge
  · intro y z hy
    apply hi
    rw [map_inf,hw,hw,map_bot]
    exact h.2 _ _ (hf.ne hy)

structure OutputName (T : Type) (C : Type) [CompleteBooleanAlgebra C] where
  ord : T → C
  total : Partition ord
  real : DigitName C

def Agrees (β : Kappa) (x : OutputName Kappa (Algebra S))
    (y : OutputName (Iio β) (At S β)) : Prop :=
  (∀ i, x.ord i ≠ ⊥ → i < β) ∧
  (∀ i, emb S β (y.ord i) = x.ord i.val) ∧ mapDigits (emb S β) y.real = x.real

def Ready (β : Kappa) (x : OutputName Kappa (Algebra S)) : Prop :=
  (∀ i, x.ord i ≠ ⊥ → i < β ∧ Early β (x.ord i)) ∧
  ∀ i n, Early β (x.real.val i n)

theorem ready_stage (cc : ChainCondition (Condition S) (Order.succ ℵ₁))
    (x : OutputName Kappa (Algebra S)) : ∃ β, Ready β x := by
  let T := {i | x.ord i ≠ ⊥}
  have ht : #T ≤ ℵ₁ := Order.lt_succ_iff.mp
    (cc.completion T (fun i => x.ord i.val) (fun i => i.property) (fun i j h =>
      x.total.2 _ _ (Subtype.val_injective.ne h)))
  obtain ⟨α,hα⟩ := small_stages_bounded ht
  obtain ⟨β,hβ⟩ := local_family cc ht (fun i : T => x.ord i.val)
  have hn : #(ℕ × ℕ) ≤ ℵ₁ := (mk_le_aleph0 (α := ℕ × ℕ)).trans aleph0_lt_aleph_one.le
  obtain ⟨γ,hγ⟩ := local_family cc hn (fun i : ℕ × ℕ => x.real.val i.1 i.2)
  refine ⟨max α (max β γ),?_,?_⟩
  · intro i hi
    exact ⟨(hα i hi).trans_le (le_max_left _ _),
      (hβ ⟨i,hi⟩).mono ((le_max_left _ _).trans (le_max_right _ _))⟩
  · intro i n
    exact (hγ (i,n)).mono ((le_max_right _ _).trans (le_max_right _ _))

theorem Ready.descend {α β : Kappa} {x : OutputName Kappa (Algebra S)}
    (h : Ready α x) (hab : α ≤ β) :
    ∃ y, Agrees β x y := by
  have hs (i) (hi : x.ord i ≠ ⊥) : i < β := (h.1 i hi).1.trans_le hab
  have he (i : Iio β) : Early β (x.ord i.val) := by
    by_cases e : x.ord i.val = ⊥
    · exact ⟨⊥,(map_bot _).trans e.symm⟩
    exact (h.1 i.val e).2.mono hab
  obtain ⟨v,hv,hm⟩ := restrict_partition β x.ord x.total (@Subtype.val _ (· ∈ Iio β))
    Subtype.val_injective (fun i hi => ⟨⟨i,hs i hi⟩,rfl⟩) he
  choose w hw hw' using fun i => restrict_partition β (x.real.val i) (x.real.property i)
    id Function.injective_id (fun j _ => ⟨j,rfl⟩) (fun n => (h.2 i n).mono hab)
  exact ⟨⟨v,hv,⟨w,hw⟩⟩,hs,hm,Subtype.ext (funext fun i => funext (hw' i))⟩

end Michael.Article.IterationFacts
end
