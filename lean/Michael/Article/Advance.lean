module
public import Michael.Iteration.Separative
public import Michael.Forcing.Proper

/-! # A local master extension formulation of the iteration argument

Cuts are relative to the countably many indices in a model. For a set
W of conditions from the model, Hit q J W says that their J-projections
are predense below q. The master tests and the requests are traces
on the model. All comparisons are comparisons in the original preorder.

Only single-coordinate extension and selection of a compatible request
on the current prefix are inputs. No preservation at a limit, no chain
condition and no master for the full iteration are assumed.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

def Hit (q : Condition S) (J : Set ι) (W : Set (Condition S)) : Prop :=
  ∀ r ≤ q, ∃ w ∈ W, Compatible r (w.cut J)

structure Data (S : System.{0,0} ι) where
  I : Set ι
  small : I.Countable
  test : ℕ → Set (Condition S)
  nonempty : ∀ n, (test n).Nonempty
  requests : Set (Set (Condition S))
  supp : ∀ W ∈ requests, ∀ w ∈ W, w.support ⊆ I

namespace Data
variable (d : Data S)

def Cut (J : Set ι) : Prop :=
  J ⊆ d.I ∧ ∀ i ∈ J, ∀ j ∈ d.I, j < i → j ∈ J

def Good (J : Set ι) (q : Condition S) : Prop :=
  q.support ⊆ J ∧ ∀ n, Hit q J (d.test n)

def pre (i : ι) := d.I ∩ Iio i
def post (i : ι) := d.I ∩ Iic i

/-- A master may be extended across one iterand while keeping a
projected request in the generic filter. The earlier part stays fixed. -/
def Successors : Prop :=
  ∀ i ∈ d.I, ∀ q, d.Good (d.pre i) q → ∀ W ∈ d.requests, Hit q (d.pre i) W →
    ∃ t, d.Good (d.post i) t ∧ t.cut (d.pre i) = q ∧ Hit t (d.post i) W

/-- Parent choices in W are decided on J. Later refinements with
compatible J-projections must choose the same parent. -/
structure Next (J : Set ι) (W V : Set (Condition S)) : Prop where
  parent : ∀ v ∈ V, ∃ w ∈ W, v ≤ w ∧
    ∀ u ∈ V, Compatible (u.cut J) (v.cut J) → u ≤ w

/-- Prefix selection, in the form used at a single earlier stage.
One refines a name for a condition in W to meet the n-th dense set. -/
def Selection : Prop :=
  ∀ i ∈ d.I, ∀ q, d.Good (d.pre i) q → ∀ W ∈ d.requests, Hit q (d.pre i) W →
    ∀ n, ∃ V ∈ d.requests, V ⊆ d.test n ∧ Next (d.pre i) W V ∧ Hit q (d.pre i) V

def Lift (K : Set ι) : Prop :=
  ∀ J ⊆ K, d.Cut J → ∀ q, d.Good J q → ∀ W ∈ d.requests, Hit q J W →
    ∃ t, d.Good K t ∧ t.cut J = q ∧ Hit t K W

theorem cut_pre (i : ι) : d.Cut (d.pre i) :=
  ⟨inter_subset_left,fun _ hi _ hj h => ⟨hj,h.trans hi.2⟩⟩

theorem cut_eq_pre [WellFoundedLT ι] {J K : Set ι} (h : d.Cut J) (hK : d.Cut K)
    (hsub : J ⊆ K) (hne : J ≠ K) : ∃ i ∈ K, J = d.pre i := by
  have ne : (K \ J).Nonempty := by
    by_contra he
    exact hne (Subset.antisymm hsub (fun i hi => of_not_not fun hx => he ⟨i,hi,hx⟩))
  obtain ⟨i,⟨hi,hn⟩,hm⟩ := wellFounded_lt.has_min _ ne
  refine ⟨i,hi,Subset.antisymm ?_ ?_⟩
  · intro j hj
    refine ⟨h.1 hj,lt_of_not_ge ?_⟩
    intro he
    exact hn (he.eq_or_lt.elim (fun e => e.symm ▸ hj) (h.2 j hj i (hK.1 hi)))
  · intro j hj
    exact of_not_not fun e => hm j ⟨hK.2 i hi j hj.1 hj.2,e⟩ hj.2

theorem extend_successor (hs : d.Successors) (i : ι) (hi : i ∈ d.I)
    (ih : d.Lift (d.pre i)) : d.Lift (d.post i) := by
  intro J hJ hj q hq W hw hit
  by_cases he : i ∈ J
  · have eq : d.post i = J := Subset.antisymm (fun j hj' =>
      (show j ≤ i from hj'.2).eq_or_lt.elim (fun e => e.symm ▸ he) (hj.2 _ he j hj'.1)) hJ
    rw [eq]
    exact ⟨q,hq,Condition.cut_eq_self hq.1,hit⟩
  have sub : J ⊆ d.pre i := by
    intro j hj'
    exact ⟨hj.1 hj',lt_of_le_of_ne (hJ hj').2 (fun e => he (e ▸ hj'))⟩
  obtain ⟨r,hr,hreq,hrt⟩ := ih J sub hj q hq W hw hit
  obtain ⟨t,ht,htr,htw⟩ := hs i hi r hr W hw hrt
  refine ⟨t,ht,?_,htw⟩
  rw [← Condition.cut_cut t sub,htr,hreq]

end Data
end Michael.Article.Advance
end
