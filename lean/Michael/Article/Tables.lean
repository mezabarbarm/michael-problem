module
public import Michael.Article.Columns

/-! # Lemma 5.1. A single ground sequence of restricted names
A real argument has a stage and an index in an enumeration. An ordinal
argument uses the first coordinate. The function number specifies its
arity and the sorts of its arguments. Taking all finite lists at once
also allows arbitrary mixed arities and a countable family.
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

abbrev Key := ℕ × List (Kappa × OmegaOne)
abbrev KeyAt (δ : Kappa) := ℕ × List (Iio δ × OmegaOne)
def forget (δ : Kappa) (k : KeyAt δ) : Key :=
  (k.1,k.2.map fun a => (a.1.val,a.2))

theorem keys_small (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (δ : Kappa) : #(KeyAt δ) ≤ ℵ₁ := by
  let X := Iio δ × OmegaOne
  have hx : #X ≤ 𝔠 := mk_product ((mk_Iio_kappa δ).trans_eq ch.symm)
    (mk_omegaOne.trans ch.symm).le
  let f (l : List X) (i : ℕ) := l[i]?
  have hf : Function.Injective f := fun _ _ h => List.ext_getElem? (congrFun h)
  exact (mk_product (mk_nat.trans_le aleph0_le_continuum)
    ((mk_le_of_injective hf).trans (mk_sequences (mk_optional hx)))).trans_eq ch

theorem list_lift (ξ : Kappa) (l : List (Kappa × OmegaOne)) (h : ∀ a ∈ l, a.1 < ξ) :
    ∃ t : List (Iio ξ × OmegaOne), (t.map fun a => (a.1.val,a.2)) = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨t,ht⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨(⟨a.1,h a List.mem_cons_self⟩,a.2)::t, by rw [List.map_cons,ht]⟩

theorem key_before {δ : Kappa} (hd : CountableBoundsBelow δ) (k : KeyAt δ) :
    ∃ ξ < δ, ∃ t : KeyAt ξ, forget ξ t = forget δ k := by
  let l := (forget δ k).2
  have hl (a) (ha : a ∈ l) : a.1 < δ := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact b.1.property
  obtain ⟨ξ,hξ,h⟩ := hd _ (l.finite_toSet.countable.image Prod.fst)
    (by rintro _ ⟨a,ha,rfl⟩; exact hl a ha)
  obtain ⟨t,ht⟩ := list_lift ξ l (fun a ha => h _ (mem_image_of_mem _ ha))
  exact ⟨ξ,hξ,(k.1,t),Prod.ext rfl ht⟩

abbrev Catalogue (S : System.{0,0} Kappa) :=
  ∀ β : Kappa, OmegaOne → DigitName (At S β)

def CoversAt (f : Catalogue S) (β : Kappa) : Prop :=
  ∀ x : DigitName (At S β), (⨆ i, agreeDigits x (f β i)) = ⊤

def liftCode (f : Catalogue S) (δ : Kappa) (u : Iio δ × OmegaOne) :
    DigitName (At S δ) :=
  mapDigits (restriction S (IsLowerSet.Iio u.1.val) (Iio_subset_Iio u.1.property.le)).embedding
    (f u.1.val u.2)

theorem cover_limit (hp : Proper (Condition S)) (f : Catalogue S) (hf : ∀ β, CoversAt f β)
    {δ : Kappa} (hd : CountableBoundsBelow δ) (x : DigitName (At S δ)) :
    (⨆ k, agreeDigits x (liftCode f δ k)) = ⊤ := by
  apply Completion.eq_top_iff.mpr
  intro p
  apply le_iff_dense.mpr
  intro d _
  obtain ⟨q,hq,β,hβ,y,hy⟩ := stage_continuity hd hp x d
  refine ⟨q,hq,?_⟩
  let j := (restriction S (IsLowerSet.Iio β) (Iio_subset_Iio hβ.le)).embedding
  have hc : (⨆ i, agreeDigits (mapDigits j y) (liftCode f δ (⟨β,hβ⟩,i))) = ⊤ := by
    simpa only [map_iSup,map_agreeDigits,map_top,liftCode,j] using congrArg j (hf β y)
  rw [← inf_top_eq (value q),← hc,inf_iSup_eq]
  exact iSup_le fun i => le_iSup_of_le (⟨β,hβ⟩,i)
    ((inf_le_inf hy le_rfl).trans (agreeDigits_trans _ _ _))

theorem lemma_5_1 {R : Presentation S} {L : Type}
    (A : Labels R L) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁)
    (hs : Separative (Condition S)) (hp : Proper (Condition S)) :
    ∃ f : Catalogue S, (∀ β, CoversAt f β) ∧
    ∀ H : Key → OutputName Kappa (Algebra S),
    ∃ C : Set Kappa, IsClub C ∧ ∀ δ ∈ C, Order.cof (Iio δ) = ℵ₁ →
      (∀ x : DigitName (At S δ), (⨆ k, agreeDigits x (liftCode f δ k)) = ⊤) ∧
      ∃ T : KeyAt δ → OutputName (Iio δ) (At S δ),
        ∀ k, Agrees δ (H (forget δ k)) (T k) := by
  choose f hf using A.omegaOne_cover ch hL hs hp
  refine ⟨f,hf,?_⟩
  intro H
  have cc := A.chain_condition ch hL hs hp
  choose b hb using fun k => ready_stage cc (H k)
  choose ρ hρ using fun ξ => bounded (keys_small ch ξ) (fun k => b (forget ξ k))
  refine ⟨_,closure_club ρ,?_⟩
  intro δ hcl hδ
  have hd := countableBoundsBelow_of_cof hδ
  refine ⟨cover_limit hp f hf hd,?_⟩
  apply Classical.axiomOfChoice
  intro k
  apply (hb (forget δ k)).descend
  obtain ⟨ξ,hξ,t,ht⟩ := key_before hd k
  rw [← ht]
  exact ((hρ ξ t).trans (hcl ξ hξ)).le

end Michael.Article.IterationFacts
end
