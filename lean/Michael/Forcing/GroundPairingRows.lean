module

public import Michael.Forcing.GroundDoubling
public import Michael.Forcing.GroundRecursionCodes

/-!
# Internal binary codes of pairs of natural numbers

For each a the row starts at 2a+1 and each succeeding entry doubles the
preceding one. The row and the family of rows are graphs in the base.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundPairStep (a d i g y : M) : Prop :=
  (isEmptySet i ∧ ∃ z, graphAt d a z ∧ isSuccessor z y) ∨
    ∃ j z, isSuccessor j i ∧ graphAt g j z ∧ graphAt d z y

def groundPairStepF (a d i g y : Fin n) : Code n :=
  (isEmptySetF i ⊓ exQ (graphAtF d.castSucc a.castSucc (Fin.last n) ⊓
    isSuccessorF (Fin.last n) y.castSucc)) ⊔ exQ (exQ
      (isSuccessorF (Fin.last n).castSucc i.castSucc.castSucc ⊓
        (graphAtF g.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
          graphAtF d.castSucc.castSucc (Fin.last (n+1)) y.castSucc.castSucc)))

theorem realize_groundPairStep (a d i g y : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundPairStepF a d i g y).Realize e v ↔
      groundPairStep (v a) (v d) (v i) (v g) (v y) := by
  simp only [groundPairStepF,groundPairStep,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_isEmptySet,
    realize_graphAt,realize_isSuccessor,Fin.snoc_last,Fin.snoc_castSucc]

def groundPairRow (w d a f : M) : Prop :=
  groundSolution w w (groundPairStepF 0 1 2 3 4) ![a,d] f

def groundPairRowF (w d a f : Fin n) : Code n :=
  groundSolutionF (groundPairStepF 0 1 2 3 4) ![a,d] w w f

theorem realize_groundPairRow (w d a f : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundPairRowF w d a f).Realize e v ↔ groundPairRow (v w) (v d) (v a) (v f) := by
  rw [groundPairRowF,realize_groundSolution]
  have he : v ∘ ![a,d] = ![v a,v d] := by funext i; fin_cases i <;> rfl
  rw [he]
  rfl

def groundPairFamily (w d E : M) : Prop :=
  functionOn E w ∧ ∀ a f, graphAt E a f → groundPairRow w d a f

def groundPairValue (E a i z : M) : Prop := ∃ f, graphAt E a f ∧ graphAt f i z

def groundPairValueF (E a i z : Fin n) : Code n :=
  exQ (graphAtF E.castSucc a.castSucc (Fin.last n) ⊓
    graphAtF (Fin.last n) i.castSucc z.castSucc)

theorem realize_groundPairValue (E a i z : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundPairValueF E a i z).Realize e v ↔ groundPairValue (v E) (v a) (v i) (v z) := by
  simp only [groundPairValueF,groundPairValue,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w d a i j g y E f z : M}

theorem groundPairStep.zero (h : groundPairStep a d i g y) (he : isEmptySet i) :
    ∃ z, graphAt d a z ∧ isSuccessor z y := by
  rcases h with ⟨_,h⟩ | ⟨j,_,hj,_,_⟩
  · exact h
  · exact (he j ((hj j).mpr (.inr rfl))).elim

theorem groundPairStep.successor (hw : omegaSet w) (hi : belongs i w)
    (hs : isSuccessor j i) (h : groundPairStep a d i g y) :
    ∃ z, graphAt g j z ∧ graphAt d z y := by
  rcases h with ⟨he,_⟩ | ⟨k,z,hk,hz,hy⟩
  · exact (he j ((hs j).mpr (.inr rfl))).elim
  · have hjw := hw.transitive i hi j ((hs j).mpr (.inr rfl))
    have hkw := hw.transitive i hi k ((hk k).mpr (.inr rfl))
    obtain rfl := hs.injective (hw.member_ordinal hjw) (hw.member_ordinal hkw) hk
    exact ⟨z,hz,hy⟩

theorem ground_pair_row (hw : omegaSet w) (hd : groundDoubling w d) (ha : belongs a w) :
    ∃! f, groundPairRow w d a f := by
  have realize (i g y : M) :
      groundStep (groundPairStepF 0 1 2 3 4) ![a,d] i g y ↔ groundPairStep a d i g y :=
    realize_groundPairStep _ _ _ _ _ _ _
  apply ground_bounded_recursion w w hw.transitive
  intro i hi g hg
  simp only [realize]
  rcases hw.zero_or_successor hi with he | ⟨j,hjw,hs⟩
  · obtain ⟨z,hz,ha',hu⟩ := hd.1.2 a ha
    obtain ⟨y,hy,hzy⟩ := hw.1.2 z hz
    refine ⟨y,⟨hy,.inl ⟨he,z,ha',hzy⟩⟩,?_⟩
    intro y' hy'
    obtain ⟨z',hz',hzy'⟩ := hy'.2.zero he
    obtain rfl := hu z' hz'
    exact hzy'.unique hzy
  · obtain ⟨z,hz,hjz,hu⟩ := hg.2 j ((hs j).mpr (.inr rfl))
    obtain ⟨y,hy,hzy,hv⟩ := hd.1.2 z hz
    refine ⟨y,⟨hy,.inr ⟨j,z,hs,hjz,hzy⟩⟩,?_⟩
    intro y' hy'
    obtain ⟨z',hz',hzy'⟩ := hy'.2.successor hw hi hs
    exact hv y' (hu z' hz' ▸ hzy')

theorem groundPairRow.equation (hf : groundPairRow w d a f) (h : graphAt f i y) :
    groundPairStep a d i f y := by
  obtain ⟨g,hg,hgf,hs⟩ := hf.2 i y h
  have hs' : groundPairStep a d i g y := (realize_groundPairStep _ _ _ _ _ _ _).mp hs
  rcases hs' with he | ⟨j,z,hj,hz,hzy⟩
  · exact .inl he
  · obtain ⟨p,hp,hpair⟩ := hz
    exact .inr ⟨j,z,hj,⟨p,hgf p hp,hpair⟩,hzy⟩

theorem ground_pair_family (hw : omegaSet w) (hd : groundDoubling w d) :
    ∃ E, groundPairFamily w d E := by
  obtain ⟨B,E,hE,h⟩ := ground_function w (groundPairRowF 0 1 2 3) ![w,d] (by
    intro a ha
    simp only [realize_groundPairRow]
    exact ground_pair_row hw hd ha)
  have hf : functionOn E w := ⟨B,hE.1⟩
  refine ⟨E,hf,fun a f haf => ?_⟩
  exact (realize_groundPairRow _ _ _ _ _ _).mp ((h a (hf.domain haf) f).mp haf)

theorem groundPairFamily.value_existsUnique (hE : groundPairFamily w d E)
    (ha : belongs a w) (hi : belongs i w) : ∃! z, groundPairValue E a i z := by
  obtain ⟨B,h⟩ := hE.1
  obtain ⟨f,_,hf,hu⟩ := h.2 a ha
  obtain ⟨z,_,hz,hv⟩ := (hE.2 a f hf).1.2 i hi
  refine ⟨z,⟨f,hf,hz⟩,?_⟩
  rintro z' ⟨f',hf',hz'⟩
  exact hv z' (hu f' hf' ▸ hz')

theorem groundPairFamily.value_mem (hE : groundPairFamily w d E)
    (hv : groundPairValue E a i z) : belongs z w := by
  obtain ⟨f,hf,hz⟩ := hv
  have h := (hE.2 a f hf).1
  have hi : belongs i w := functionOn.domain (f := f) (A := w) ⟨w,h⟩ hz
  exact h.value hi hz

theorem groundPairFamily.value_zero (hE : groundPairFamily w d E)
    (hv : groundPairValue E a i z) (he : isEmptySet i) :
    ∃ y, graphAt d a y ∧ isSuccessor y z := by
  obtain ⟨f,hf,hz⟩ := hv
  exact ((hE.2 a f hf).equation hz).zero he

theorem groundPairFamily.value_successor (hw : omegaSet w) (hE : groundPairFamily w d E)
    (hi : belongs i w) (hs : isSuccessor j i) (hv : groundPairValue E a i z) :
    ∃ y, groundPairValue E a j y ∧ graphAt d y z := by
  obtain ⟨f,hf,hz⟩ := hv
  obtain ⟨y,hy,hyz⟩ := ((hE.2 a f hf).equation hz).successor hw hi hs
  exact ⟨y,⟨f,hf,hy⟩,hyz⟩

end Michael.Internal
