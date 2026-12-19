module

public import Michael.Forcing.GroundBitCover
public import Michael.Forcing.GroundProperChain

/-!
# Additional dense tests deciding a name for a subset of omega

Each condition can force a bit to be present, force it to be absent,
or leave it undecided. Two relations on omega record the positive and
negative decisions of a countable list of conditions.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R Q S F w V W D i f A B a b : M}

def groundBitYes (F V d i : M) : Prop :=
  ∃ a A, graphAt F d a ∧ graphAt V i A ∧ belongs a A

def groundBitYesF (F V d i : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc
  let a := (Fin.last n).castSucc
  let A := Fin.last (n+1)
  exQ (exQ (graphAtF (l F) (l d) a ⊓ (graphAtF (l V) (l i) A ⊓ belongsF a A)))

theorem realize_groundBitYes (F V d i : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBitYesF F V d i).Realize e v ↔ groundBitYes (v F) (v V) (v d) (v i) := by
  simp only [groundBitYesF,groundBitYes,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,Fin.snoc_castSucc,Fin.snoc_last]

def groundBitNo (S F V d i : M) : Prop :=
  ∃ a A, graphAt F d a ∧ graphAt V i A ∧ ∀ b, graphAt S b a → ¬belongs b A

def groundBitNoF (S F V d i : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc
  let a := (Fin.last n).castSucc
  let A := Fin.last (n+1)
  let b := Fin.last (n+2)
  exQ (exQ (graphAtF (l F) (l d) a ⊓ (graphAtF (l V) (l i) A ⊓
    allQ (impQ (graphAtF (l S).castSucc b a.castSucc) (notQ (belongsF b A.castSucc))))))

theorem realize_groundBitNo (S F V d i : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBitNoF S F V d i).Realize e v ↔ groundBitNo (v S) (v F) (v V) (v d) (v i) := by
  simp only [groundBitNoF,groundBitNo,exQ,allQ,impQ,notQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_graphAt,realize_belongs,Fin.snoc_castSucc,Fin.snoc_last]

def groundBitTest (P S F V i D : M) : Prop :=
  ∀ d, belongs d D ↔ belongs d P ∧ (groundBitYes F V d i ∨ groundBitNo S F V d i)

def groundBitTestF (P S F V i D : Fin n) : Code n :=
  let d := Fin.last n
  allQ (iffQ (belongsF d D.castSucc) (belongsF d P.castSucc ⊓
    (groundBitYesF F.castSucc V.castSucc d i.castSucc ⊔
      groundBitNoF S.castSucc F.castSucc V.castSucc d i.castSucc)))

theorem realize_groundBitTest (P S F V i D : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBitTestF P S F V i D).Realize e v ↔
      groundBitTest (v P) (v S) (v F) (v V) (v i) (v D) := by
  simp only [groundBitTestF,groundBitTest,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,BoundedFormula.realize_sup,
    realize_groundBitYes,realize_groundBitNo,realize_belongs,Fin.snoc_castSucc,Fin.snoc_last]

def groundBitMarks (w S F V f A B : M) : Prop :=
  ∀ m d, graphAt f m d → ∀ i, belongs i w →
    (graphAt A m i ↔ groundBitYes F V d i) ∧ (graphAt B m i ↔ groundBitNo S F V d i)

def groundBitMarksF (w S F V f A B : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc
  let m := (Fin.last n).castSucc.castSucc
  let d := (Fin.last (n+1)).castSucc
  let i := Fin.last (n+2)
  allQ (allQ (impQ (graphAtF f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (allQ (impQ (belongsF i (l w))
      (iffQ (graphAtF (l A) m i) (groundBitYesF (l F) (l V) d i) ⊓
        iffQ (graphAtF (l B) m i) (groundBitNoF (l S) (l F) (l V) d i))))))

theorem realize_groundBitMarks (w S F V f A B : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBitMarksF w S F V f A B).Realize e v ↔
      groundBitMarks (v w) (v S) (v F) (v V) (v f) (v A) (v B) := by
  simp only [groundBitMarksF,groundBitMarks,allQ,impQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_iff,BoundedFormula.realize_inf,
    realize_groundBitYes,realize_groundBitNo,realize_belongs,realize_graphAt,
    Fin.snoc_castSucc,Fin.snoc_last]

theorem groundBitTest.dense (h : groundBitTest P S F V i D)
    (ho : preorderOn P R) (hf : GroundProjection F P R Q S)
    (hv : groundBits Q S w V) (hi : belongs i w) : groundDense P R D := by
  obtain ⟨A,hA,_⟩ := hv.1.entry hi
  refine ⟨fun d hd => ((h d).mp hd).1,fun p hp => ?_⟩
  obtain ⟨a,_,hpa,_⟩ := hf.graph.2 p hp
  by_cases he : ∃ b, graphAt S b a ∧ belongs b A
  · obtain ⟨b,hba,hb⟩ := he
    obtain ⟨d,hdp,hdb⟩ := hf.lift hpa hba
    exact ⟨d,(h d).mpr ⟨(ho.2.1 _ _ hdp).1,.inl ⟨b,A,hdb,hA,hb⟩⟩,hdp⟩
  exact ⟨p,(h p).mpr ⟨hp,.inr ⟨a,A,hpa,hA,fun b hb h' => he ⟨b,hb,h'⟩⟩⟩,ho.1 p hp⟩

variable [M ⊨ ZFC.theory]

theorem ground_bit_test (P S F V i : M) : ∃! D, groundBitTest P S F V i D := by
  obtain ⟨D,hD⟩ := ground_separate P
    (groundBitYesF 1 2 4 3 ⊔ groundBitNoF 0 1 2 4 3) ![S,F,V,i]
  have hd : groundBitTest P S F V i D := by
    intro d
    simp only [hD,BoundedFormula.realize_sup,realize_groundBitYes,realize_groundBitNo]
    rfl
  exact ⟨D,hd,fun _ h => extensionality fun d => (h d).trans (hd d).symm⟩

theorem groundBits.tests (hv : groundBits Q S w V)
    (ho : preorderOn P R) (hf : GroundProjection F P R Q S) :
    ∃ E, embeds E w ∧ groundDenseFamily P R E ∧
      ∀ i, belongs i w → ∃ D, belongs D E ∧ groundBitTest P S F V i D := by
  obtain ⟨E,H,hH,he⟩ := ground_function w (groundBitTestF 0 1 2 3 4 5) ![P,S,F,V] (by
    intro i _
    simp only [realize_groundBitTest]
    exact ground_bit_test P S F V i)
  simp only [realize_groundBitTest] at he
  refine ⟨E,hH.reverse,?_,?_⟩
  · intro D hd
    obtain ⟨i,hi,hid⟩ := hH.2 D hd
    exact ((he i hi D).mp hid).dense ho hf hv hi
  · intro i hi
    obtain ⟨D,hd,hid,_⟩ := hH.1.2 i hi
    exact ⟨D,hd,(he i hi D).mp hid⟩

theorem ground_bit_marks (hf : functionGraph f w P) (hD : groundProduct D w w)
    (S F V : M) : ∃ A B, isSubset A D ∧ isSubset B D ∧ groundBitMarks w S F V f A B := by
  obtain ⟨A,hA⟩ := ground_graph w w (exQ (graphAtF 0 3 5 ⊓ groundBitYesF 1 2 5 4)) ![f,F,V]
  obtain ⟨B,hB⟩ := ground_graph w w (exQ (graphAtF 0 4 6 ⊓ groundBitNoF 1 2 3 6 5)) ![f,S,F,V]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundBitYes,realize_groundBitNo] at hA hB
  refine ⟨A,B,?_,?_,?_⟩
  · intro p hp
    obtain ⟨m,hm,i,hi,_,hpair⟩ := (hA p).mp hp
    exact (hD p).mpr ⟨m,hm,i,hi,hpair⟩
  · intro p hp
    obtain ⟨m,hm,i,hi,_,hpair⟩ := (hB p).mp hp
    exact (hD p).mpr ⟨m,hm,i,hi,hpair⟩
  · intro m d hd i hi
    have ff : functionOn f w := ⟨P,hf⟩
    have hm := ff.domain hd
    obtain ⟨p,hp⟩ := pairCode_exists m i
    rw [graphAt_iff hp,graphAt_iff hp,hA,hB]
    refine ⟨⟨?_,fun h => ⟨m,hm,i,hi,⟨d,hd,h⟩,hp⟩⟩,
      ⟨?_,fun h => ⟨m,hm,i,hi,⟨d,hd,h⟩,hp⟩⟩⟩
    · rintro ⟨_,_,_,_,⟨d',hd',h⟩,hp'⟩
      obtain ⟨rfl,rfl⟩ := hp.inj hp'
      obtain rfl := ff.single hd hd'
      exact h
    · rintro ⟨_,_,_,_,⟨d',hd',h⟩,hp'⟩
      obtain ⟨rfl,rfl⟩ := hp.inj hp'
      obtain rfl := ff.single hd hd'
      exact h

end Michael.Internal
