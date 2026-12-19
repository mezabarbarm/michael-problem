module

public import Michael.Forcing.GroundLottery
public import Michael.Ultra.GroundPresentation

/-!
# The lottery indices in the internal model

The empty set is the star. Every other tag is a nondecreasing
function on the internal natural numbers above the identity.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w W i I D P F : M}

def groundMonPlus (w i : M) : Prop :=
  functionGraph i w w ∧ groundUltraMono i ∧ ∀ j a, graphAt i j a → isSubset j a

def groundMonPlusF (w i : Fin n) : Code n :=
  let j := (Fin.last n).castSucc
  let a := Fin.last (n+1)
  functionGraphF i w w ⊓ (groundUltraMonoF i ⊓
    allQ (allQ (impQ (graphAtF i.castSucc.castSucc j a) (isSubsetF j a))))

theorem realize_groundMonPlus (w i : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundMonPlusF w i).Realize e v ↔ groundMonPlus (v w) (v i) := by
  simp only [groundMonPlusF,groundMonPlus,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_functionGraph,
    realize_groundUltraMono,realize_graphAt,realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

def groundTags (w I : M) : Prop :=
  ∀ i, belongs i I ↔ isEmptySet i ∨ groundMonPlus w i

def groundTagsF (w I : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) I.castSucc)
    (isEmptySetF (Fin.last n) ⊔ groundMonPlusF w.castSucc (Fin.last n)))

theorem realize_groundTags (w I : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundTagsF w I).Realize e v ↔ groundTags (v w) (v I) := by
  simp only [groundTagsF,groundTags,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_sup,realize_belongs,realize_isEmptySet,
    realize_groundMonPlus,Fin.snoc_last,Fin.snoc_castSucc]

def groundLotteryFamily (I D P F : M) : Prop :=
  functionOn F I ∧ ∀ i, belongs i I → ∀ A,
    graphAt F i A ↔ (isEmptySet i ∧ A = P) ∨ (¬isEmptySet i ∧ A = D)

def groundLotteryFamilyF (I D P F : Fin n) : Code n :=
  let i := (Fin.last n).castSucc
  let A := Fin.last (n+1)
  functionOnF F I ⊓ allQ (impQ (belongsF (Fin.last n) I.castSucc) (allQ
    (iffQ (graphAtF F.castSucc.castSucc i A) ((isEmptySetF i ⊓ sameF A P.castSucc.castSucc) ⊔
      (notQ (isEmptySetF i) ⊓ sameF A D.castSucc.castSucc)))))

theorem realize_groundLotteryFamily (I D P F : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLotteryFamilyF I D P F).Realize e v ↔
      groundLotteryFamily (v I) (v D) (v P) (v F) := by
  simp only [groundLotteryFamilyF,groundLotteryFamily,allQ,iffQ,impQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_imp,
    BoundedFormula.realize_not,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
    realize_functionOn,realize_belongs,realize_isEmptySet,realize_graphAt,realize_same,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundMonPlus.nonempty (h : groundMonPlus w i) (hw : omegaSet w) : ¬isEmptySet i := by
  obtain ⟨a,ha,_⟩ := hw.1.1
  obtain ⟨_,_,⟨p,hp,_⟩,_⟩ := h.1.2 a ha
  exact fun he => he p hp

variable [M ⊨ ZFC.theory]

theorem omegaSet.monPlus (hw : omegaSet w) : ∃ i, groundMonPlus w i := by
  obtain ⟨i,hi,he⟩ := ground_definable_function w w (sameF 0 1) (default : Fin 0 → M)
    Eq (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨_,rfl,fun _ he => he.symm⟩)
    (fun _ hx _ he => he ▸ hx)
  have hf : functionOn i w := ⟨w,hi⟩
  have h (j a : M) (hj : graphAt i j a) := (he j (hf.domain hj) a).mp hj
  refine ⟨i,hi,fun j k a b hjk ha hb => ?_,fun j a ha => ?_⟩
  · obtain rfl := h j a ha
    obtain rfl := h k b hb
    exact (hw.member_ordinal (hf.domain hb)).1 j hjk
  · obtain rfl := h j a ha
    exact fun _ => id

theorem omegaSet.indexSize_powers (hw : omegaSet w) (hW : powerSet W w) :
    groundIndexSize W := by
  obtain ⟨D,hd,_⟩ := ground_product W W
  obtain ⟨e,he,he'⟩ := hw.1.1
  exact ⟨⟨e,w,(hW e).mpr (fun _ hx => (he' _ hx).elim),(hW w).mpr (fun _ => id),
    fun eq => he' e (eq.symm ▸ he)⟩,D,hd,ground_powerset_square hw hW hd⟩

theorem ground_tags (hw : omegaSet w) : ∃! I, groundTags w I := by
  obtain ⟨e,_,he⟩ := hw.1.1
  obtain ⟨E,hE⟩ := doubleton_exists e e
  obtain ⟨X,hX,_⟩ := ground_functions w w
  obtain ⟨A,hA⟩ := ground_separate X (groundMonPlusF 0 1) ![w]
  obtain ⟨I,hI⟩ := ground_union₂ E A
  simp only [realize_groundMonPlus] at hA
  have h : groundTags w I := by
    intro i
    refine (hI i).trans (or_congr ?_ ?_)
    · exact (singleton_iff.mpr hE i).trans ⟨fun e => e.symm ▸ he,fun h => h.unique he⟩
    · exact (hA i).trans ⟨And.right,fun hi => ⟨(hX i).mpr hi.1,hi⟩⟩
  exact ⟨I,h,fun _ h' => extensionality fun i => (h' i).trans (h i).symm⟩

theorem groundTags.small (h : groundTags w I) (hw : omegaSet w) (hW : powerSet W w) :
    embeds I W := by
  obtain ⟨X,hX,_⟩ := ground_functions w w
  obtain ⟨e,_,he⟩ := hw.1.1
  refine (hw.indexSize_powers hW).adjoin (x := e)
    (hX.countable_code hw (embeds.refl w) (embeds.refl w) hW) ?_
  intro i hi
  rcases (h i).mp hi with he'|hi
  · exact .inr (he'.unique he)
  · exact .inl ((hX i).mpr hi.1)

theorem groundTags.other (h : groundTags w I) (hw : omegaSet w) (i : M) (_ : belongs i I) :
    ∃ j, belongs j I ∧ j ≠ i := by
  by_cases hi : isEmptySet i
  · obtain ⟨j,hj⟩ := hw.monPlus
    exact ⟨j,(h j).mpr (.inr hj),fun eq => hj.nonempty hw (eq.symm ▸ hi)⟩
  obtain ⟨e,_,he⟩ := hw.1.1
  exact ⟨e,(h e).mpr (.inl he),fun eq => hi (eq ▸ he)⟩

theorem ground_lottery_family (I D P : M) : ∃ F, groundLotteryFamily I D P F := by
  let φ : Code 4 := (isEmptySetF 2 ⊓ sameF 3 1) ⊔ (notQ (isEmptySetF 2) ⊓ sameF 3 0)
  have he (i A : M) : φ.Realize default (Fin.snoc (Fin.snoc ![D,P] i) A) ↔
      (isEmptySet i ∧ A = P) ∨ (¬isEmptySet i ∧ A = D) := by
    simp only [φ,notQ,BoundedFormula.realize_not,BoundedFormula.realize_inf,
      BoundedFormula.realize_sup,realize_isEmptySet,realize_same]
    rfl
  obtain ⟨B,F,hF,h⟩ := ground_function I φ ![D,P] (by
    intro i _
    simp only [he]
    by_cases hi : isEmptySet i
    · simp [hi]
    · simp [hi])
  exact ⟨F,⟨B,hF.1⟩,fun i hi A => (h i hi A).trans (he i A)⟩

end Michael.Internal
