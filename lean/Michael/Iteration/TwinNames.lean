module

public import Michael.Iteration.TwinCode
public import Michael.First.Graph

/-!
# The continuum at every short stage, Appendix A.3

The code of a countable list is augmented by the decisions of one
distinguished name for a real. Only the first list has a master. The
second can be the fixed representative of any realized diagram.
-/

@[expose] public section

open Set Cardinal BooleanValued BooleanValued.BVSet
open Michael.Forcing Michael.Forcing.Completion
open Michael.First (DigitName graph graphSpace)

namespace Michael.Iteration

variable {C : Type} [CompleteBooleanAlgebra C]

/-- The common part of the two partitions at every coordinate. -/
noncomputable def agreeDigits (x y : DigitName C) : C :=
  ⨅ i, ⨆ n, x.val i n ⊓ y.val i n

theorem agreeDigits_left (x y : DigitName C) (i n : ℕ) :
    agreeDigits x y ⊓ x.val i n ≤ y.val i n := by
  apply (inf_le_inf (iInf_le _ i) le_rfl).trans
  rw [iSup_inf_eq]
  apply iSup_le
  intro k
  by_cases h : k = n
  · subst k
    exact inf_le_left.trans inf_le_right
  · exact (inf_le_inf inf_le_left le_rfl).trans (((x.property i).2 k n h).le.trans bot_le)

theorem agreeDigits_graph (x y : DigitName C) :
    agreeDigits x y ≤ (graph x.val =ᴮ graph y.val) := by
  have hm (x y : DigitName C) (z : BVSet.{0,0} C) :
      agreeDigits x y ⊓ (z ∈ᴮ graph x.val) ≤ (z ∈ᴮ graph y.val) := by
    simp only [graph,mem_mk,inf_iSup_eq,← inf_assoc]
    exact iSup_mono fun i => inf_le_inf (agreeDigits_left x y i.1 i.2) le_rfl
  have he : agreeDigits x y = agreeDigits y x := by
    unfold agreeDigits
    exact iInf_congr fun _ => iSup_congr fun _ => inf_comm _ _
  rw [bvEq_eq_iInf_mem_iff]
  apply le_iInf
  intro z
  exact le_inf (le_himp_iff.mpr (hm x y z)) (he.le.trans (le_himp_iff.mpr (hm y x z)))

/-- A cover by names is actual Boolean equality to a single indexed
set of graphs, including arbitrary mixed members. -/
theorem cover_eq_graphSpace {T : Type} (f : T → DigitName C)
    (hf : ∀ x : DigitName C, (⨆ t, agreeDigits x (f t)) = ⊤) :
    (graphSpace C =ᴮ BVSet.mk T (fun t => graph (f t).val) (fun _ => ⊤)) = ⊤ := by
  apply top_unique
  rw [bvEq_eq_iInf_mem_iff]
  apply le_iInf
  intro z
  simp only [graphSpace,mem_mk,top_inf_eq]
  apply le_inf
  · rw [le_himp_iff,top_inf_eq]
    apply iSup_le
    intro d
    rw [← inf_top_eq (z =ᴮ graph d.val), ← hf d,inf_iSup_eq]
    exact iSup_mono fun t => (inf_le_inf le_rfl (agreeDigits_graph _ _)).trans (bvEq_trans _ _ _)
  · rw [le_himp_iff,top_inf_eq]
    exact iSup_le fun t => le_iSup_of_le (f t) le_rfl

namespace Labels

variable {ι : Type} [LinearOrder ι] {S : System ι} {R : Presentation S}
  {L : Type} {J : Set ι}

abbrev RealAt (S : System ι) (J : Set ι) := DigitName (Completion (Stage S J))

def digitTest (x : RealAt S J) (i : ℕ) : Set (Condition S) :=
  {p | ∃ n, value (p.project J) ≤ x.val i n}

theorem dense_digitTest (hl : IsLowerSet J) (x : RealAt S J) (i : ℕ) :
    External.Dense (digitTest x i) := by
  intro p
  have h : Forces (value (p.project J)) (⨆ n, x.val i n) :=
    le_top.trans_eq (x.property i).1.symm
  obtain ⟨q,hq,n,hn⟩ := forces_iSup_iff.mp h (p.project J) le_rfl
  obtain ⟨r,hr,he,_⟩ := Condition.lift_project hl p q hq
  exact ⟨r,⟨n,by rw [he]; exact hn⟩,hr⟩

open scoped Classical in
noncomputable def digitRecord (x : RealAt S J) (i : ℕ) (p : Condition S) : Option ℕ :=
  if h : p ∈ digitTest x i then some (Classical.choose h) else none

theorem digit_record_agree {x y : RealAt S J} {i : ℕ} {p p' : Condition S}
    (h : p ∈ digitTest x i) (he : digitRecord x i p = digitRecord y i p') :
    ∃ k, value (p.project J) ≤ x.val i k ∧ value (p'.project J) ≤ y.val i k := by
  refine ⟨Classical.choose h,Classical.choose_spec h,?_⟩
  rw [digitRecord,dite_eq_left h,digitRecord] at he
  split at he
  · rename_i h'
    rw [Option.some.inj he]
    exact Classical.choose_spec h'
  · contradiction

abbrev RealDiagram (L : Type) (J : Set ι) := Diagram L J × (ℕ → ℕ → Option ℕ)

omit [LinearOrder ι] in
theorem mk_realDiagram (hL : #L ≤ 𝔠) (hJ : #J ≤ 𝔠) : #(RealDiagram L J) ≤ 𝔠 :=
  mk_product (mk_diagram hL hJ)
    (mk_sequences (mk_sequences (mk_optional (mk_nat.trans_le aleph0_le_continuum))))

variable (A : Labels R L)

noncomputable def realDiagram (J : Set ι) (s : (ℕ → Condition S) × RealAt S J) :
    RealDiagram L J :=
  (A.diagram J s.1,fun i k => digitRecord s.2 i (s.1 k))

variable [WellFoundedLT ι]

theorem same_real (hs : Separative (Condition S)) (hl : IsLowerSet J)
    {p p' : ℕ → Condition S} {q : Condition S} {x y : RealAt S J}
    (hm : A.Covered q p) (hd : Master (range p) (range (digitTest x)) q)
    (he : A.realDiagram J (p,x) = A.realDiagram J (p',y)) :
    value (q.project J) ≤ agreeDigits x y := by
  obtain ⟨ht,hrec⟩ := Prod.mk.inj he
  apply le_iInf
  intro i
  apply le_iff_dense.mpr
  intro r hr
  obtain ⟨s,hsq,heq,_⟩ := Condition.lift_project hl q r hr
  obtain ⟨d,⟨hdec,k,rfl⟩,t,hts,htd⟩ :=
    hd _ (mem_range_self i) (dense_digitTest hl x i) s hsq
  have htw := A.matching hl hs hm ht k
  have ht' := (htw t (hts.trans hsq)).mp (htd.trans ((p k).le_cut J))
  obtain ⟨n,hx,hy⟩ := digit_record_agree hdec (congrFun (congrFun hrec i) k)
  refine ⟨t.project J,(Condition.project_mono hl hts).trans_eq heq,le_iSup_of_le n ?_⟩
  exact le_inf ((value_mono (Condition.project_mono hl htd)).trans hx)
    ((value_mono ((Condition.project_le_iff hl).mpr ht')).trans hy)

include A in
/-- Enumerate all realized countable diagrams by one family of
representatives. Below every condition the name is captured on a
stronger prefix, so the entire Boolean value of this cover is one. -/
theorem real_cover (hL : #L ≤ 𝔠) (hJ : #J ≤ 𝔠) (hl : IsLowerSet J)
    (hs : Separative (Condition S)) (hp : Proper (Condition S)) :
    ∃ T : Type, #T ≤ 𝔠 ∧ ∃ f : T → RealAt S J,
      ∀ x : RealAt S J, (⨆ t, agreeDigits x (f t)) = ⊤ := by
  let T := ↥(range (A.realDiagram J))
  choose rep hrep using fun t : T => t.property
  refine ⟨T,(mk_le_of_injective (Subtype.val_injective (p := fun x => x ∈ range
    (A.realDiagram J)))).trans (mk_realDiagram hL hJ),fun t => (rep t).2,?_⟩
  intro x
  apply Completion.eq_top_iff.mpr
  intro r
  apply forces_iSup_iff.mpr
  intro d _
  obtain ⟨q,hq,p,_,hm,hd⟩ := A.master_hull hp d.val (countable_range (digitTest x))
  let t : T := ⟨_,mem_range_self (p,x)⟩
  have he : A.realDiagram J (p,x) = A.realDiagram J ((rep t).1,(rep t).2) := (hrep t).symm
  exact ⟨q.project J,(Condition.project_le_iff hl).mpr hq,t,A.same_real hs hl hm hd he⟩

include A in
theorem ch_cover (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (hL : #L ≤ ℵ₁) (hJ : #J ≤ ℵ₁)
    (hl : IsLowerSet J) (hs : Separative (Condition S)) (hp : Proper (Condition S)) :
    ∃ T : Type, #T ≤ ℵ₁ ∧ ∃ f : T → RealAt S J,
      (graphSpace (Completion (Stage S J)) =ᴮ
        BVSet.mk T (fun t => graph (f t).val) (fun _ => ⊤)) = ⊤ := by
  obtain ⟨T,ht,f,hf⟩ := A.real_cover (hL.trans_eq ch.symm) (hJ.trans_eq ch.symm) hl hs hp
  exact ⟨T,ht.trans_eq ch,f,cover_eq_graphSpace f hf⟩

end Labels
end Michael.Iteration
