module

public import Michael.Ultra.GroundUltrafilter
public import Michael.Forcing.GroundSequences

/-!
# Internal ultrafilters containing all length tails

An unbounded length graph suffices for freeness and for splitting of
the full trees. Domination, selector and thinning requirements for the
second component are separate additional conditions on the basis.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω U w L i A B : M}

/-- Maximality among bases suffices to express the ultrafilter laws. -/
def groundUltraF (Ω U : Fin n) : Code n :=
  let X := Fin.last n
  let D := Fin.last (n+1)
  let s := Fin.last (n+2)
  groundFilterBasisF Ω U ⊓ allQ (impQ (isSubsetF X Ω.castSucc)
    (impQ (allQ (impQ (belongsF D U.castSucc.castSucc)
      (exQ (belongsF s D.castSucc ⊓ belongsF s X.castSucc.castSucc))))
      (belongsF X U.castSucc)))

def groundFreeF (Ω U : Fin n) : Code n :=
  groundUltraF Ω U ⊓ allQ (allQ (impQ (singletonSetF (Fin.last (n+1)) (Fin.last n).castSucc)
    (notQ (belongsF (Fin.last (n+1)) U.castSucc.castSucc))))

def groundLengthTail (Ω L i A : M) : Prop :=
  ∀ e, belongs e A ↔ belongs e Ω ∧ ∃ m, graphAt L e m ∧ belongs i m

def groundLengthTailF (Ω L i A : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) A.castSucc) (belongsF (Fin.last n) Ω.castSucc ⊓
    exQ (graphAtF L.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
      belongsF i.castSucc.castSucc (Fin.last (n+1)))))

theorem realize_groundLengthTail (Ω L i A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLengthTailF Ω L i A).Realize a v ↔ groundLengthTail (v Ω) (v L) (v i) (v A) := by
  simp only [groundLengthTailF,groundLengthTail,allQ,exQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundLong (Ω w L U : M) : Prop :=
  ∀ i, belongs i w → ∃ A, belongs A U ∧ groundLengthTail Ω L i A

def groundLongF (Ω w L U : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) w.castSucc) (exQ (belongsF (Fin.last (n+1))
    U.castSucc.castSucc ⊓ groundLengthTailF Ω.castSucc.castSucc L.castSucc.castSucc
      (Fin.last n).castSucc (Fin.last (n+1)))))

theorem realize_groundLong (Ω w L U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLongF Ω w L U).Realize a v ↔ groundLong (v Ω) (v w) (v L) (v U) := by
  simp only [groundLongF,groundLong,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_groundLengthTail,Fin.snoc_last,Fin.snoc_castSucc]

private theorem meets_iff (hu : ultrafilterOn Ω U) (hA : isSubset A Ω) :
    belongs A U ↔ ∀ D, belongs D U → ∃ s, belongs s D ∧ belongs s A := by
  constructor
  · intro ha D hd
    obtain ⟨E,he,hE⟩ := hu.intersection D A hd ha
    by_contra hn
    exact hu.proper E (fun s hs => hn ⟨s,(hE s).mp hs⟩) he
  · intro h
    obtain ⟨Y,hy,h'|h'⟩ := hu.decide A hA
    · exact h'
    obtain ⟨s,hs,hsa⟩ := h Y h'
    exact (((hy s).mp hs).2 hsa).elim

variable [M ⊨ ZFC.theory]

theorem realize_groundUltra (Ω U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraF Ω U).Realize a v ↔ ultrafilterOn (v Ω) (v U) := by
  simp only [groundUltraF,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundFilterBasis,
    realize_isSubset,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]
  constructor
  · rintro ⟨hb,hmax⟩
    have hup (X Y : M) (hx : belongs X (v U)) (hxy : isSubset X Y) (hy : isSubset Y (v Ω)) :
        belongs Y (v U) := by
      apply hmax Y hy
      intro D hd
      obtain ⟨E,he,hed,hex⟩ := hb.refine D X hd hx
      obtain ⟨s,hs⟩ := hb.proper E he
      exact ⟨s,hed s hs,hxy s (hex s hs)⟩
    refine ⟨hb.typed,?_,?_,hup,?_,?_⟩
    · obtain ⟨A,ha⟩ := hb.inhabited
      exact hup _ _ ha (hb.typed A ha) (fun _ => id)
    · intro A h ha
      obtain ⟨s,hs⟩ := hb.proper A ha
      exact h s hs
    · intro X Y hx hy
      obtain ⟨E,he,hex,hey⟩ := hb.refine X Y hx hy
      obtain ⟨Z,hz,_⟩ := ground_regular_inf X Y
      exact ⟨Z,hup _ _ he (fun s hs => (hz s).mpr ⟨hex s hs,hey s hs⟩)
        (fun s hs => hb.typed X hx s ((hz s).mp hs).1),hz⟩
    · intro X hx
      obtain ⟨Y,hy⟩ := ground_separate (v Ω) (notQ (belongsF 1 0)) ![X]
      simp only [notQ,BoundedFormula.realize_not,realize_belongs] at hy
      have hY (s : M) : belongs s Y ↔ belongs s (v Ω) ∧ ¬ belongs s X := hy s
      refine ⟨Y,hY,or_iff_not_imp_left.mpr fun hn => ?_⟩
      have h := mt (hmax X hx) hn
      push Not at h
      obtain ⟨D,hd,hdx⟩ := h
      exact hup D Y hd (fun s hs => (hY s).mpr ⟨hb.typed D hd s hs,hdx s hs⟩)
        (fun s hs => ((hY s).mp hs).1)
  · intro hu
    refine ⟨⟨⟨_,hu.univ⟩,hu.typed,?_,?_⟩,fun _ hx => (meets_iff hu hx).mpr⟩
    · intro A ha
      by_contra hn
      exact hu.proper A (fun s hs => hn ⟨s,hs⟩) ha
    · intro A D ha hd
      obtain ⟨E,he,hE⟩ := hu.intersection A D ha hd
      exact ⟨E,he,fun s hs => ((hE s).mp hs).1,fun s hs => ((hE s).mp hs).2⟩

theorem realize_groundFree (Ω U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundFreeF Ω U).Realize a v ↔ freeOn (v Ω) (v U) := by
  simp only [groundFreeF,freeOn,allQ,impQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_not,BoundedFormula.realize_inf,
    realize_groundUltra,realize_singletonSet,realize_belongs,Fin.snoc_last,Fin.snoc_castSucc]

theorem ground_length_tail (Ω L i : M) : ∃! A, groundLengthTail Ω L i A := by
  obtain ⟨A,hA⟩ := ground_separate Ω (exQ (graphAtF 0 2 3 ⊓ belongsF 1 3)) ![L,i]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_belongs] at hA
  have h : groundLengthTail Ω L i A := hA
  exact ⟨A,h,fun _ h' => extensionality fun x => (h' x).trans (h x).symm⟩

theorem groundLong.free (h : groundLong Ω w L U) (hu : ultrafilterOn Ω U)
    (hl : functionGraph L Ω w) : freeOn Ω U := by
  refine ⟨hu,?_⟩
  intro e X he hx
  have he' := hu.typed X hx e ((he e).mpr rfl)
  obtain ⟨i,hi,hei,hw⟩ := hl.2 e he'
  obtain ⟨A,ha,ht⟩ := h i hi
  obtain ⟨D,hd,hD⟩ := hu.intersection X A hx ha
  apply hu.proper D _ hd
  intro s hs
  obtain ⟨hsx,hsa⟩ := (hD s).mp hs
  obtain rfl := (he s).mp hsx
  obtain ⟨_,m,hm,him⟩ := (ht s).mp hsa
  exact ground_not_self i (hw m hm ▸ him)

theorem ground_long_ultrafilter (hw : omegaSet w) (hl : functionGraph L Ω w)
    (hun : ∀ i, belongs i w → ∃ e, belongs e Ω ∧ ∃ m, graphAt L e m ∧ belongs i m) :
    ∃ U, freeOn Ω U ∧ groundLong Ω w L U := by
  obtain ⟨B,hB⟩ := ground_image w (groundLengthTailF 0 1 2 3) ![Ω,L] (fun i _ => by
    simp only [realize_groundLengthTail]
    exact ground_length_tail Ω L i)
  simp only [realize_groundLengthTail] at hB
  have hb (A : M) : belongs A B ↔ ∃ i, belongs i w ∧ groundLengthTail Ω L i A := hB A
  have hbase : groundFilterBasis Ω B := by
    obtain ⟨o,ho,_⟩ := hw.1.1
    obtain ⟨A,hA,_⟩ := ground_length_tail Ω L o
    refine ⟨⟨A,(hb A).mpr ⟨o,ho,hA⟩⟩,?_,?_,?_⟩
    · intro D hd e he
      obtain ⟨_,_,ht⟩ := (hb D).mp hd
      exact ((ht e).mp he).1
    · intro D hd
      obtain ⟨i,hi,ht⟩ := (hb D).mp hd
      obtain ⟨e,he,h⟩ := hun i hi
      exact ⟨e,(ht e).mpr ⟨he,h⟩⟩
    · intro D E hd he
      obtain ⟨i,hi,ht⟩ := (hb D).mp hd
      obtain ⟨j,hj,hs⟩ := (hb E).mp he
      have sub {i j D E : M} (ht : groundLengthTail Ω L i D)
          (hs : groundLengthTail Ω L j E) (hij : belongs i j) : isSubset E D := by
        intro e he
        obtain ⟨he,m,hm,hjm⟩ := (hs e).mp he
        exact (ht e).mpr ⟨he,m,hm,(hw.member_ordinal (hl.value he hm)).1 j hjm i hij⟩
      rcases ground_ordinal_compare (hw.member_ordinal hi) (hw.member_ordinal hj) with h|rfl|h
      · exact ⟨E,he,sub ht hs h,fun _ => id⟩
      · obtain rfl := (ground_length_tail Ω L i).unique ht hs
        exact ⟨D,hd,fun _ => id,fun _ => id⟩
      · exact ⟨D,hd,fun _ => id,sub hs ht h⟩
  obtain ⟨U,hu,hs⟩ := hbase.extend
  have hlong : groundLong Ω w L U := by
    intro i hi
    obtain ⟨A,hA,_⟩ := ground_length_tail Ω L i
    exact ⟨A,hs A ((hb A).mpr ⟨i,hi,hA⟩),hA⟩
  exact ⟨U,hlong.free hu hl,hlong⟩

theorem omegaSet.freeUltrafilter (hw : omegaSet w) : ∃ U, freeOn w U := by
  obtain ⟨L,hL,h⟩ := ground_definable_function w w (sameF 0 1) (default : Fin 0 → M)
    Eq (fun _ _ => realize_same _ _ _ _) (fun x _ => ⟨x,rfl,fun _ he => he.symm⟩)
    (fun _ hx _ he => he ▸ hx)
  obtain ⟨U,hu,_⟩ := ground_long_ultrafilter hw hL (by
    intro i hi
    obtain ⟨j,hj,hs⟩ := hw.1.2 i hi
    exact ⟨j,hj,j,(h j hj j).mpr rfl,(hs i).mpr (.inr rfl)⟩)
  exact ⟨U,hu⟩

end Michael.Internal
