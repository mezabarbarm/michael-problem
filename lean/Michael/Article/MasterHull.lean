module
public import Michael.Article.PrefixChoice

/-! # From a countable hull to coherent requests
The closure requirements on the hull concern elementary choices only.
In particular the dense test for a request is constructed here and
its density is proved in PrefixChoice. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Set Michael.Forcing Michael.Forcing.Completion Michael.Iteration
open scoped Classical
noncomputable section
namespace Michael.Article.Advance
variable {ι : Type} [LinearOrder ι] {S : System.{0,0} ι}

structure Hull (S : System.{0,0} ι) where
  M : Set (Condition S)
  E : Set (Set (Condition S))
  I : Set ι
  small : I.Countable
  conditions : M.Countable
  subsets : E.Countable
  support : ∀ p ∈ M, p.support ⊆ I
  singleton : ∀ p ∈ M, {p} ∈ E
  dense : ℕ → Set (Condition S)
  mem : ∀ n, dense n ∈ E
  isDense : ∀ n, External.Dense (dense n)
  allDense : ∀ D ∈ E, External.Dense D → ∃ n, dense n = D
  meet : ∀ n, (dense n ∩ M).Nonempty
  challenge : ∀ i ∈ I, ∀ W ∈ E, ∀ n, Challenge i W (dense n) ∈ E
  response : ∀ i ∈ I, ∀ W ∈ E, ∀ n, Response i W (dense n) ∈ E
  resolve : ∀ i ∈ I, ∀ W ∈ E, ∀ n, ∀ p ∈ M,
    (∃ v ∈ Response i W (dense n), p ≤ v.cut (Iio i)) →
    ∃ v ∈ Response i W (dense n) ∩ M, p ≤ v.cut (Iio i)
  choose : ∀ i ∈ I, ∀ W ∈ E, ∀ v ∈ M, (∃ w ∈ W, Select i W v w) →
    ∃ w ∈ W ∩ M, Select i W v w

namespace Hull
variable (H : Hull S)

def data : Data S where
  I := H.I
  small := H.small
  test n := H.dense n ∩ H.M
  nonempty := H.meet
  requests := {U | ∃ W ∈ H.E, U = W ∩ H.M}
  supp := by
    rintro _ ⟨W,_,rfl⟩ w hw
    exact H.support w hw.2

theorem pre_hit {q : Condition S} {i : ι} {U : Set (Condition S)} :
    Hit q (H.data.pre i) (U ∩ H.M) ↔ Hit q (Iio i) (U ∩ H.M) := by
  constructor <;> intro h r hr <;> obtain ⟨w,hw,hc⟩ := h r hr <;> refine ⟨w,hw,?_⟩
  · rwa [← trim (H.support w hw.2) (Iio i)]
  · change Compatible r (w.cut (H.I ∩ Iio i))
    rwa [trim (H.support w hw.2) (Iio i)]

theorem selection : H.data.Selection := by
  rintro i hi q hq _ ⟨W,hW,rfl⟩ ht n
  let D := H.dense n
  let V := Response i W D ∩ H.M
  refine ⟨V,⟨_,H.response i hi W hW n,rfl⟩,fun _ h => ⟨h.1.1,h.2⟩,⟨?_⟩,?_⟩
  · intro v hv
    obtain ⟨w,hw,hs⟩ := H.choose i hi W hW v hv.2 hv.1.2
    refine ⟨w,hw,hs.1,?_⟩
    intro u hu hc
    obtain ⟨z,hz,hz'⟩ := hu.1.2
    change Compatible (u.cut (H.I ∩ Iio i)) (v.cut (H.I ∩ Iio i)) at hc
    rw [trim (H.support u hu.2),trim (H.support v hv.2)] at hc
    exact same_choice hw.1 hz hs hz' hc
  · apply (H.pre_hit (U := Response i W D)).mpr
    intro r hr
    obtain ⟨w,hw,b,hb,hbw⟩ := H.pre_hit.mp ht r hr
    obtain ⟨m,hm⟩ := H.allDense _ (H.challenge i hi W hW n)
      (challenge_dense _ _ _ (H.isDense n))
    have test : Hit q (H.data.pre i) (H.dense m ∩ H.M) := hq.2 m
    rw [hm] at test
    obtain ⟨p,hp,s,hs,hsp⟩ := H.pre_hit.mp test b (hb.trans hr)
    have hj := IsLowerSet.Iio i
    have hs' : p.splice s (Iio i) ≤ p := Condition.splice_le hj hsp
    have hs'' : p.splice s (Iio i) ≤ w.cut (Iio i) :=
      (Condition.project_le_iff (p := p.splice s (Iio i)) (q := w.project (Iio i)) hj).mp
        ((Condition.splice_cut p s (Iio i)).le.trans ((Condition.project_le_iff hj).mpr
          (show s ≤ (w.project (Iio i)).val from hs.trans hbw)))
    have he := hp.1.resolve_right (fun h => h w hw.1 ⟨_,hs',hs''⟩)
    obtain ⟨v,hv,hle⟩ := H.resolve i hi W hW n p hp.2 he
    have hh : p.cut (Iio i) ≤ v.cut (Iio i) :=
      (Condition.project_le_iff (q := v.project (Iio i)) hj).mpr hle
    exact ⟨v,hv,s,hs.trans hb,hsp.trans hh⟩

end Hull
end Michael.Article.Advance
end
