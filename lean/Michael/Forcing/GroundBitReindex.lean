module

public import Michael.Forcing.GroundBitCover

/-!
# Reindexing a small family of names along an injection

Pad a graph on the smaller domain by the top regular set outside the
range of the injection. Restrict every representative to this range.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R K X Y D e V W : M}

def groundBitsAlong (e V W : M) : Prop :=
  ∀ i j, graphAt e i j → ∀ A, graphAt V i A → graphAt W j A

def groundBitsAlongF (e V W : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  let A := Fin.last (n+2)
  allQ (allQ (impQ (graphAtF e.castSucc.castSucc i j)
    (allQ (impQ (graphAtF (l V) i.castSucc A) (graphAtF (l W) j.castSucc A)))))

theorem realize_groundBitsAlong (e V W : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundBitsAlongF e V W).Realize a v ↔ groundBitsAlong (v e) (v V) (v W) := by
  simp only [groundBitsAlongF,groundBitsAlong,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_graphAt,Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundBits.pullback (hw : groundBits P R X W) (he : functionGraph e D X) :
    ∃ V, groundBits P R D V ∧ groundBitsAlong e V W := by
  let φ : Code 4 := exQ (graphAtF 0 2 4 ⊓ graphAtF 1 4 3)
  have eq (i A : M) : φ.Realize default (Fin.snoc (Fin.snoc ![e,W] i) A) ↔
      ∃ j, graphAt e i j ∧ graphAt W j A := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
    rfl
  obtain ⟨U,V,hV,h⟩ := ground_function D φ ![e,W] (by
    intro i hi
    simp only [eq]
    obtain ⟨j,hj,he',_⟩ := he.2 i hi
    obtain ⟨A,hA,hu⟩ := hw.1.entry hj
    refine ⟨A,⟨j,he',hA⟩,?_⟩
    rintro B ⟨j',hj',hb⟩
    obtain rfl := he.single hi he' hj'
    exact hu B hb)
  simp only [eq] at h
  have hv : functionOn V D := ⟨U,hV.1⟩
  refine ⟨V,⟨hv,?_⟩,?_⟩
  · intro i A hA
    obtain ⟨j,_,hj⟩ := (h i (hv.domain hA) A).mp hA
    exact hw.2 j A hj
  · intro i j hij A hA
    obtain ⟨k,hik,hk⟩ := (h i (hv.domain hA) A).mp hA
    obtain rfl := he.single (hv.domain hA) hij hik
    exact hk

theorem groundBits.extend (hv : groundBits P R D V) (ho : preorderOn P R)
    (he : injectiveGraph e D X) : ∃ W, groundBits P R X W ∧ groundBitsAlong e V W := by
  let φ : Code 5 := exQ (graphAtF 0 5 3 ⊓ graphAtF 1 5 4) ⊔
    (notQ (exQ (graphAtF 0 5 3)) ⊓ sameF 4 2)
  have eq (j A : M) : φ.Realize default (Fin.snoc (Fin.snoc ![e,V,P] j) A) ↔
      (∃ i, graphAt e i j ∧ graphAt V i A) ∨ ((¬∃ i, graphAt e i j) ∧ A = P) := by
    simp only [φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_graphAt,realize_same]
    rfl
  obtain ⟨U,W,hW,h⟩ := ground_function X φ ![e,V,P] (by
    intro j _
    simp only [eq]
    by_cases hj : ∃ i, graphAt e i j
    · obtain ⟨i,hij⟩ := hj
      obtain ⟨A,hA,hu⟩ := hv.1.entry ((show functionOn e D from ⟨X,he.1⟩).domain hij)
      refine ⟨A,.inl ⟨i,hij,hA⟩,?_⟩
      rintro B (⟨k,hkj,hb⟩|⟨hn,_⟩)
      · obtain rfl := he.2 _ _ _ ⟨hij,hkj⟩
        exact hu _ hb
      · exact (hn ⟨i,hij⟩).elim
    · refine ⟨P,.inr ⟨hj,rfl⟩,?_⟩
      rintro B (⟨i,hij,_⟩|⟨_,hb⟩)
      · exact (hj ⟨i,hij⟩).elim
      · exact hb)
  simp only [eq] at h
  have hw : functionOn W X := ⟨U,hW.1⟩
  refine ⟨W,⟨hw,?_⟩,fun i j hij A hA =>
    (h j (he.1.value (hv.1.domain hA) hij) A).mpr (.inl ⟨i,hij,hA⟩)⟩
  intro j A hA
  rcases (h j (hw.domain hA) A).mp hA with ⟨i,_,hi⟩|⟨_,rfl⟩
  · exact hv.2 _ _ hi
  · refine ⟨⟨fun _ h => h,fun _ _ e _ => (ho.2.1 _ _ e).1⟩,
      fun p => ⟨fun hp => ⟨hp,?_⟩,And.left⟩⟩
    intro q hq
    have hqP := (ho.2.1 _ _ hq).1
    exact ⟨q,ho.1 q hqP,hqP⟩

theorem groundBitCover.reindex (h : groundBitCover P R X Y) (ho : preorderOn P R)
    (hi : embeds D X) (hy : embeds Y K) : ∃ Z, groundBitCover P R D Z ∧ embeds Z K := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨U,hU⟩ := ground_separate Y (groundBitsF 0 1 2 3) ![P,R,X]
  have hu (W : M) : belongs W U ↔ belongs W Y ∧ groundBits P R X W := by
    simp only [hU,realize_groundBits]
    rfl
  obtain ⟨F,hF,hf⟩ := ground_uniformize U (groundBitsF 0 1 2 5 ⊓ groundBitsAlongF 3 5 4)
    ![P,R,D,e] (by
      intro W hw
      simp only [BoundedFormula.realize_inf,realize_groundBits,realize_groundBitsAlong]
      exact ((hu W).mp hw).2.pullback he.1)
  simp only [BoundedFormula.realize_inf,realize_groundBits,realize_groundBitsAlong] at hf
  obtain ⟨Z,hZ,_⟩ := hF.range
  refine ⟨Z,?_,(hF.onto hZ).reverse.trans (hy.of_subset (fun _ h => ((hu _).mp h).1))⟩
  intro V hv p hp
  obtain ⟨W,hw,hvw⟩ := hv.extend ho he
  obtain ⟨q,hq,W',hwY,hw',hag⟩ := h W hw p hp
  obtain ⟨V',hV',_⟩ := hF.entry ((hu W').mpr ⟨hwY,hw'⟩)
  have hv' : groundBits P R D V' ∧ groundBitsAlong e V' W' := hf W' V' hV'
  refine ⟨q,hq,V',(hZ V').mpr ⟨W',hV'⟩,hv'.1,?_⟩
  intro i A B hA hB
  obtain ⟨j,_,hij,_⟩ := he.1.2 i (hv.1.domain hA)
  exact hag j A B (hvw _ _ hij _ hA) (hv'.2 _ _ hij _ hB)

end Michael.Internal
