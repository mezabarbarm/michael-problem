module

public import Michael.Iteration.GraphContinuity
public import Michael.Iteration.TwinChain
public import Michael.Forcing.CardinalPreservation

/-!
# Size conclusions for countable support iterations on omega two

The diagrams of the short stages give families indexed by omega one.
At the final stage they are combined over omega two by the continuity
theorem. This is a cover of arbitrary Boolean-valued names, not a size
bound on the collection of all names.
-/

@[expose] public section

open Set Cardinal BooleanValued BooleanValued.BVSet
open Michael.Forcing Michael.Forcing.Completion
open Michael.First (DigitName graph graphSpace)

namespace Michael.Iteration

variable {C : Type} [CompleteBooleanAlgebra C]

theorem digit_reindex {T U : Type} (h : #T ≤ #U) (f : T → DigitName C)
    (hf : ∀ x : DigitName C, (⨆ t, agreeDigits x (f t)) = ⊤) :
    ∃ g : U → DigitName C, ∀ x : DigitName C, (⨆ u, agreeDigits x (g u)) = ⊤ := by
  classical
  obtain ⟨e⟩ := h
  obtain ⟨d,_⟩ := Michael.First.extend_digits (C := C) (r := ⊥) (fun _ _ => ⊥)
    (fun _ => bot_le) (by simp)
  let g := Function.extend e f (fun _ => d)
  refine ⟨g,fun x => top_unique ?_⟩
  rw [← hf x]
  apply iSup_le
  intro t
  exact le_iSup_of_le (e t) (by rw [show g (e t) = f t from e.injective.extend_apply _ _ _])

namespace Labels

variable {S : System Kappa} {R : Presentation S} {L : Type} (A : Labels R L)

include A

theorem omegaOne_cover (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : Separative (Condition S)) (hp : Proper (Condition S)) (β : Kappa) :
    ∃ f : OmegaOne → RealAt S (Iio β),
      ∀ x : RealAt S (Iio β), (⨆ t, agreeDigits x (f t)) = ⊤ := by
  obtain ⟨T,hT,f,hf⟩ := A.real_cover (hL.trans_eq ch.symm)
    ((mk_Iio_kappa β).trans_eq ch.symm) (IsLowerSet.Iio β) hs hp
  exact digit_reindex (hT.trans_eq (ch.trans mk_omegaOne.symm)) f hf

theorem kappa_cover (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : Separative (Condition S)) (hp : Proper (Condition S)) :
    ∃ f : Kappa → DigitName (Completion (Condition S)),
      ∀ x : DigitName (Completion (Condition S)), (⨆ t, agreeDigits x (f t)) = ⊤ := by
  choose f hf using A.omegaOne_cover ch hL hs hp
  let j (β : Kappa) := (projection S (IsLowerSet.Iio β)).embedding
  let g (u : Kappa × OmegaOne) := mapDigits (j u.1) (f u.1 u.2)
  have hc : #(Kappa × OmegaOne) ≤ #Kappa := by
    rw [mk_prod,lift_id,lift_id,mk_kappa,mk_omegaOne]
    exact (mul_le_mul' le_rfl (Order.le_succ _)).trans_eq
      (Cardinal.mul_eq_self (aleph0_lt_aleph_one.le.trans (Order.le_succ _)))
  apply digit_reindex hc g
  intro x
  apply Completion.eq_top_iff.mpr
  intro p
  apply le_iff_dense.mpr
  intro d _
  obtain ⟨q,hq,β,y,hy⟩ := local_continuity countableBounds_kappa hp x d
  refine ⟨q,hq,?_⟩
  have hc : (⨆ i, agreeDigits (mapDigits (j β) y) (g (β,i))) = ⊤ := by
    simpa only [map_iSup,map_agreeDigits,map_top,g] using congrArg (j β) (hf β y)
  rw [← inf_top_eq (value q),← hc,inf_iSup_eq]
  exact iSup_le fun i => le_iSup_of_le (β,i)
    ((inf_le_inf hy le_rfl).trans (agreeDigits_trans _ _ _))

theorem final_graph_cover (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : Separative (Condition S)) (hp : Proper (Condition S)) :
    ∃ f : Kappa → DigitName (Completion (Condition S)),
      (graphSpace (Completion (Condition S)) =ᴮ
        BVSet.mk Kappa (fun t => graph (f t).val) (fun _ => ⊤)) = ⊤ := by
  obtain ⟨f,hf⟩ := A.kappa_cover ch hL hs hp
  exact ⟨f,cover_eq_graphSpace f hf⟩

theorem no_collapse (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : Separative (Condition S)) (hp : Proper (Condition S))
    {I U : Type} (hI : #I < #U) (i : I → PSet.{0}) (a : U → PSet.{0})
    (ha : ∀ i j,PSet.Equiv (a i) (a j) → i = j)
    (J : Order.Ideal (Completion (Condition S))) [J.IsPrime] (f : QuotModel J) :
    ¬ Internal.surjectiveGraph f (ground J (PSet.mk I i)) (ground J (PSet.mk U a)) :=
  proper_chain_no_internal_surjection hp (A.chain_condition ch hL hs hp) hI i a ha J f

end Labels
end Michael.Iteration
