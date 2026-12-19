module

public import Michael.Forcing.GroundCoordinateTests

/-!
# The internal chain condition for a proper iteration with small labels

The chain argument uses only the local comparison tables, the bounded
sets of children of the named orders, and properness of the full order.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] {n : ℕ}
variable {P R T C w B K κ I L p U E z : M}

theorem embeds.enumerate_from (h : embeds U w) (hw : omegaSet w) (hz : isEmptySet z)
    (hp : belongs p U) : ∃ f, surjectiveGraph f w U ∧ graphAt f z p := by
  obtain ⟨g,hg⟩ := h.surjection hp
  let r := fun i y => (isEmptySet i ∧ y = p) ∨ ∃ j, isSuccessor j i ∧ graphAt g j y
  let φ : Code 4 := (isEmptySetF 2 ⊓ sameF 3 0) ⊔ exQ (isSuccessorF 4 2 ⊓ graphAtF 1 4 3)
  have eq (i y : M) : φ.Realize default (Fin.snoc (Fin.snoc ![p,g] i) y) ↔ r i y := by
    simp only [φ,r,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_sup,realize_graphAt,realize_same,realize_isEmptySet,
      realize_isSuccessor]
    rfl
  obtain ⟨f,hf,he⟩ := ground_definable_function w U φ ![p,g] r eq (by
    intro i hi
    rcases hw.zero_or_successor hi with e | ⟨j,hj,hs⟩
    · refine ⟨p,.inl ⟨e,rfl⟩,?_⟩
      rintro y (⟨_,h⟩|⟨j,hs,_⟩)
      · exact h
      · exact (e j ((hs j).mpr (.inr rfl))).elim
    obtain ⟨y,_,hy,hu⟩ := hg.1.2 j hj
    refine ⟨y,.inr ⟨j,hs,hy⟩,?_⟩
    rintro x (⟨h,_⟩|⟨a,ha,hx⟩)
    · exact (h j ((hs j).mpr (.inr rfl))).elim
    have haw := hw.transitive _ hi _ ((ha a).mpr (.inr rfl))
    obtain rfl := hs.injective (hw.member_ordinal hj) (hw.member_ordinal haw) ha
    exact hu x hx) (by
    rintro i hi y (⟨_,rfl⟩|⟨j,hj,hy⟩)
    · exact hp
    · exact hg.1.value (hw.transitive _ hi _ ((hj j).mpr (.inr rfl))) hy)
  obtain ⟨z',hz',he'⟩ := hw.1.1
  obtain rfl := hz.unique he'
  refine ⟨f,⟨hf,?_⟩,(he z hz' p).mpr (.inl ⟨hz,rfl⟩)⟩
  intro y hy
  obtain ⟨j,hj,hjy⟩ := hg.2 y hy
  obtain ⟨i,hi,hs⟩ := hw.1.2 j hj
  exact ⟨i,hi,(he i hi y).mpr (.inr ⟨j,hs,hjy⟩)⟩

theorem groundLabeled.master_list (hl : groundLabeled T C K w κ L)
    (hs : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hproper : groundProper P R w) (hp : belongs p P) (hz : isEmptySet z)
    (he : embeds E w) (he' : groundDenseFamily P R E) :
    ∃ f q U, graphAt R q p ∧ functionGraph f w P ∧ graphAt f z p ∧
      groundListMaster L R K f q κ ∧ groundMaster R U E q ∧ surjectiveGraph f w U := by
  obtain ⟨q,U,hq,hpu,hu,hw,hm,hc⟩ := hl.hull hs ht hh hr ho hproper hp he he'
  obtain ⟨f,hf,hfp⟩ := hw.enumerate_from hs.omega hz hpu
  refine ⟨f,q,U,hq,hf.1.widen hu,hfp,?_,hm,hf⟩
  intro n s hsn i _ ha r hr'
  have hsu := hf.1.value ((show functionOn f w from ⟨U,hf.1⟩).domain hsn) hsn
  obtain ⟨d,hd,hcomp,k,hk,hdec⟩ := hc s hsu i ha r hr'
  obtain ⟨m,_,hmd⟩ := hf.2 d hd
  exact ⟨m,d,k,hmd,hcomp,hk,hdec⟩

theorem groundLabeled.chain (hl : groundLabeled T C K w κ L)
    (hs : groundIndexSystem w B K κ I C) (ht : groundRules T κ C w)
    (hh : groundHistories P κ C w) (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hproper : groundProper P R w) : groundChainBound P R K := by
  obtain ⟨z,hz,hz'⟩ := hs.omega.1.1
  apply hs.chain_of_lists (z := z) ht hh hr ho hl
  intro β hβ p hp
  obtain ⟨f,q,_,hq,hf,hfp,hm,_⟩ := hl.master_list hs ht hh hr ho hproper hp hz'
    (embeds.subset (hs.omega.transitive _ hz)) (fun d hd => (hz' d hd).elim)
  exact ⟨f,q,hq,hf,hfp,fun n s hsn i hi => hm n s hsn i (hs.second.cardinal.1.1 _ hβ _ hi)⟩

theorem groundIndexSystem.chain_of_proper (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    {φ : Code (n+8)} {v : Fin n → M}
    (he : ∀ i t, graphAt T i t → ∃ U, groundRestriction U T i ∧
      groundRegularRecipe φ v K C w i U t)
    (hproper : groundProper P R w) : groundChainBound P R K := by
  obtain ⟨L,hl⟩ := ht.labels he
  exact hl.chain h ht hh hr ho hproper

end Michael.Internal
