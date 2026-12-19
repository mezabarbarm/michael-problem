module
public import Michael.Article.ModelIso

/-! # Lemma A.1 with elementary submodels and the actual projected filters -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open Set Order Michael.Forcing Michael.Iteration
open scoped Classical
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
noncomputable section
namespace Michael.Article.Twins.Models
variable {ι : Type} [LinearOrder ι] {S : System ι} {R : Presentation S}
  {A : Labels R OmegaOne}

open Object
variable {M N : Model A} {G : PFilter (Condition S)} {I : Set ι}

def Initial (M : Model A) (I : Set ι) : Prop :=
  (∀ i ∈ I, idx i ∈ M) ∧ ∀ i ∈ I, ∀ j, idx j ∈ M → j < i → j ∈ I

def tests (M : Model A) (I : Set ι) : Set (Set (Condition S)) :=
  {D | ∃ p, condition p ∈ M ∧
    (D = successorTest p ∨ ∃ i ∈ I, D = successorTest (p.cut (Iio i)))}

theorem reads_of_generic (hs : ∀ i, (R.iterand i).Separative)
    (hc : (M : Set (Object A)).Countable)
    (hg : External.GenericFor G (tests M I)) : Reads G (trace M hc) I := by
  intro p hp
  exact ⟨hg _ ⟨p,hp,Or.inl rfl⟩ (dense_successorTest (R.separative hs) p),
    fun i hi => hg _ ⟨p,hp,Or.inr ⟨i,hi,rfl⟩⟩ (dense_successorTest (R.separative hs) _)⟩

theorem lemma_A_1_elementary [WellFoundedLT ι] (hs : ∀ i, (R.iterand i).Separative)
    (σ : M ≃[lang] N) (hm : (M : Set (Object A)).Countable) (hn : (N : Set (Object A)).Countable)
    (hI : Initial M I) (hJ : Initial N I)
    (fixed : ∀ i (hi : i ∈ I), (σ ⟨idx i,hI.1 i hi⟩).val = idx i)
    (hg : External.GenericFor G (tests M I ∪ tests N I))
    (gen : ∀ D, family D ∈ M → External.Dense D → ∃ d, condition d ∈ M ∧ d ∈ D ∧ d ∈ G)
    (p : Condition S) (hp : condition p ∈ M) (q : Condition S)
    (hq : (σ ⟨condition p,hp⟩).val = condition q) :
    (∀ i ∈ I,
      (p.project (Iio i) ∈ (projection S (IsLowerSet.Iio i)).push G ↔
        q.project (Iio i) ∈ (projection S (IsLowerSet.Iio i)).push G) ∧
      (p.project (Iic i) ∈ (projection S (IsLowerSet.Iic i)).push G ↔
        q.project (Iic i) ∈ (projection S (IsLowerSet.Iic i)).push G)) ∧
    (I = {i | idx i ∈ M} → I = {i | idx i ∈ N} → (p ∈ G ↔ q ∈ G)) := by
  obtain ⟨f,hf,hf'⟩ := restrict_iso σ hm hn
  have h : Common f I := by
    refine ⟨fun {i} hi => hI.1 i hi,fun {i} hi => hJ.1 i hi,hI.2,hJ.2,?_⟩
    intro i hi
    exact Object.idx.inj ((hf ⟨i,hI.1 i hi⟩).symm.trans (fixed i hi))
  have hM : Reads G (trace M hm) I :=
    reads_of_generic hs hm (fun D hd => hg D (Or.inl hd))
  have hN : Reads G (trace N hn) I :=
    reads_of_generic hs hn (fun D hd => hg D (Or.inr hd))
  obtain ⟨hcut,hend⟩ := lemma_A_1 h hM hN gen
  let x : (trace M hm).poset := ⟨p,hp⟩
  have he : (f.cond x).val = q := Object.condition.inj ((hf' x).symm.trans hq)
  rw [← he]
  refine ⟨?_,fun a b => hend a b x⟩
  intro i hi
  rw [mem_projection_iff,mem_projection_iff,mem_projection_iff,mem_projection_iff]
  exact hcut i hi x

end Michael.Article.Twins.Models
end
