module

public import Michael.Ultra.GroundFullUltrafilter
public import Michael.First.GroundLabelTestRules

/-!
# The lottery of the two internal carriers

All nonempty tags use the same order of closed rich families.
The empty tag uses an ultrafilter tree order with both selector and
color requirements whenever internal CH holds. The size proof works
before comparison with the first uncountable ordinal.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w W D P Q Z m : M}

def groundLabelPart (w D : M) : Prop :=
  ∃ A d X R, groundLabelOrder w A d X D R

def groundLabelPartF (w D : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (groundLabelOrderF (l w) (Fin.last n).castSucc.castSucc.castSucc
    (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+2)).castSucc (l D) (Fin.last (n+3))))))

theorem realize_groundLabelPart (w D : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLabelPartF w D).Realize e v ↔ groundLabelPart (v w) (v D) := by
  simp only [groundLabelPartF,groundLabelPart,exQ,BoundedFormula.realize_ex,
    realize_groundLabelOrder,Fin.snoc_last,Fin.snoc_castSucc]

def groundUltraPart (w P : M) : Prop :=
  ∃ Ω L U R t, groundUltraEnhanced w Ω U ∧ groundUltraPresentation w Ω L U P R t

def groundUltraPartF (w P : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc
  let Ω := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let L := (Fin.last (n+1)).castSucc.castSucc.castSucc
  let U := (Fin.last (n+2)).castSucc.castSucc
  exQ (exQ (exQ (exQ (exQ (groundUltraEnhancedF (l w) Ω U ⊓
    groundUltraPresentationF (l w) Ω L U (l P) (Fin.last (n+3)).castSucc (Fin.last (n+4)))))))

def groundComponentSum (w D P Q Z m : M) : Prop :=
  ∃ I F, groundTags w I ∧ groundLotteryFamily I D P F ∧ groundLottery I F Q Z m

def groundComponentSumF (w D P Q Z m : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let I := (Fin.last n).castSucc
  let F := Fin.last (n+1)
  exQ (exQ (groundTagsF (l w) I ⊓ (groundLotteryFamilyF I (l D) (l P) F ⊓
    groundLotteryF I F (l Q) (l Z) (l m))))

theorem realize_groundComponentSum (w D P Q Z m : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundComponentSumF w D P Q Z m).Realize e v ↔
      groundComponentSum (v w) (v D) (v P) (v Q) (v Z) (v m) := by
  simp only [groundComponentSumF,groundComponentSum,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundTags,realize_groundLotteryFamily,
    realize_groundLottery,Fin.snoc_last,Fin.snoc_castSucc]

def groundSum (w Q Z m : M) : Prop :=
  ∃ D P, groundLabelPart w D ∧ groundUltraPart w P ∧ groundComponentSum w D P Q Z m

def groundSumF (w Q Z m : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let D := (Fin.last n).castSucc
  let P := Fin.last (n+1)
  exQ (exQ (groundLabelPartF (l w) D ⊓ (groundUltraPartF (l w) P ⊓
    groundComponentSumF (l w) D P (l Q) (l Z) (l m))))

variable [M ⊨ ZFC.theory]

theorem realize_groundUltraPart (w P : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundUltraPartF w P).Realize e v ↔ groundUltraPart (v w) (v P) := by
  simp only [groundUltraPartF,groundUltraPart,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundUltraEnhanced,realize_groundUltraPresentation,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem realize_groundSum (w Q Z m : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundSumF w Q Z m).Realize e v ↔ groundSum (v w) (v Q) (v Z) (v m) := by
  simp only [groundSumF,groundSum,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundLabelPart,realize_groundUltraPart,
    realize_groundComponentSum,Fin.snoc_last,Fin.snoc_castSucc]

theorem ground_component_sum (hw : omegaSet w) (D P : M) :
    ∃ Q Z m, groundComponentSum w D P Q Z m := by
  obtain ⟨I,hi,_⟩ := ground_tags hw
  obtain ⟨F,hf⟩ := ground_lottery_family I D P
  obtain ⟨m,_,hm⟩ := hw.1.1
  obtain ⟨Q,Z,hq⟩ := ground_lottery hf.1 hm
  exact ⟨Q,Z,m,I,F,hi,hf,hq⟩

theorem ground_sum (hw : omegaSet w) : ∃ Q Z m, groundSum w Q Z m := by
  obtain ⟨A,d,X,D,R,hd,_⟩ := ground_label_order hw
  obtain ⟨Ω,L,U,P,S,t,he,hp⟩ := ground_enhanced_presentation hw
  obtain ⟨Q,Z,m,hq⟩ := ground_component_sum hw D P
  exact ⟨Q,Z,m,D,P,⟨A,d,X,R,hd⟩,⟨Ω,L,U,S,t,he,hp⟩,hq⟩

theorem groundSum.order (h : groundSum w Q Z m) : forcingOrder Q Z m := by
  obtain ⟨_,_,_,_,_,_,_,_,hl⟩ := h
  exact hl.order

theorem groundSum.small (h : groundSum w Q Z m) (hw : omegaSet w) (hW : powerSet W w) :
    embeds Q W := by
  obtain ⟨D,P,⟨_,_,_,_,hd⟩,⟨_,_,_,_,_,_,hp⟩,I,F,hi,hf,hl⟩ := h
  apply hl.small (hw.indexSize_powers hW) (hi.small hw hW)
  intro i hI A ha
  rcases (hf.2 i hI A).mp ha with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact hp.small hw hW (embeds.refl W)
  · exact hd.small hW (embeds.refl W)

theorem groundSum.separative (h : groundSum w Q Z m) (hw : omegaSet w) : separativeOn Q Z := by
  obtain ⟨D,P,⟨_,_,X,R,hd⟩,⟨_,_,_,S,t,_,hp⟩,I,F,hi,hf,hl⟩ := h
  apply hl.separative (hi.other hw)
  intro i hI
  by_cases he : isEmptySet i
  · have ho := hp.laws hw
    exact ⟨P,S,t,(hf.2 i hI P).mpr (.inl ⟨he,rfl⟩),hp.2.2.2.2.2.2.1,ho.1,ho.2.1⟩
  · exact ⟨D,R,X,(hf.2 i hI D).mpr (.inr ⟨he,rfl⟩),hd.2.2,hd.order,hd.separative⟩

end Michael.Internal
