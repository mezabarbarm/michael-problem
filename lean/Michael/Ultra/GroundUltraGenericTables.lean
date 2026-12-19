module

public import Michael.Ultra.GroundUltraGenericRequests

/-! # Two internal tables on all finite nodes

Before taking a generic, fix one table for the preceding endpoint and
one for a bound on every earlier digit. They are defined on the whole
tree, independently of further thinning or the name of the narrow sets.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M]
variable {w Ω L U P R t T s i e : M} {G : Set M}

variable {j m A r C F l : M} {n : ℕ}

def groundRowCeiling (A r : M) : Prop :=
  ∀ v, belongs v A → ∀ k b, graphAt v k b → belongs b r

def groundRowCeilingF (A r : Fin n) : Code n :=
  let v := Fin.last n
  let j := (Fin.last (n+1)).castSucc
  let b := Fin.last (n+2)
  allQ (impQ (belongsF v A.castSucc) (allQ (allQ (impQ
    (graphAtF v.castSucc.castSucc j b) (belongsF b r.castSucc.castSucc.castSucc)))))

theorem realize_groundRowCeiling (A r : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRowCeilingF A r).Realize a v ↔ groundRowCeiling (v A) (v r) := by
  simp only [groundRowCeilingF,groundRowCeiling,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundNodeCeiling (s r : M) : Prop :=
  ∀ j e, graphAt s j e → ∀ m A, pairCode e m A → groundRowCeiling A r

def groundNodeCeilingF (s r : Fin n) : Code n :=
  let j := (Fin.last n).castSucc
  let e := Fin.last (n+1)
  let m := (Fin.last (n+2)).castSucc
  let A := Fin.last (n+3)
  allQ (allQ (impQ (graphAtF s.castSucc.castSucc j e)
    (allQ (allQ (impQ (pairCodeF e.castSucc.castSucc m A)
      (groundRowCeilingF A r.castSucc.castSucc.castSucc.castSucc))))))

theorem realize_groundNodeCeiling (s r : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundNodeCeilingF s r).Realize a v ↔ groundNodeCeiling (v s) (v r) := by
  simp only [groundNodeCeilingF,groundNodeCeiling,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_pairCode,realize_graphAt,realize_groundRowCeiling,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundNodeLeft (i s l : M) : Prop :=
  (isEmptySet i ∧ isEmptySet l) ∨ ∃ j e A, isSuccessor j i ∧ graphAt s j e ∧ pairCode e l A

def groundNodeLeftF (i s l : Fin n) : Code n :=
  let u := fun k : Fin n => k.castSucc.castSucc.castSucc
  let j := (Fin.last n).castSucc.castSucc
  let e := (Fin.last (n+1)).castSucc
  let A := Fin.last (n+2)
  (isEmptySetF i ⊓ isEmptySetF l) ⊔ exQ (exQ (exQ
    (isSuccessorF j (u i) ⊓ (graphAtF (u s) j e ⊓ pairCodeF e (u l) A))))

theorem realize_groundNodeLeft (i s l : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundNodeLeftF i s l).Realize a v ↔ groundNodeLeft (v i) (v s) (v l) := by
  simp only [groundNodeLeftF,groundNodeLeft,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_sup,realize_isEmptySet,realize_isSuccessor,realize_pairCode,
    realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

structure groundNodeTables (w t C F : M) : Prop where
  prev : functionGraph C t w
  left : functionGraph F t w
  ceiling : ∀ s r, graphAt C s r → groundNodeCeiling s r
  cut : ∀ s l, graphAt F s l → ∀ i, functionOn s i → groundNodeLeft i s l

variable [M ⊨ ZFC.theory]

theorem groundUltraRow.ceiling (hw : omegaSet w) (hA : groundUltraRow w m A) :
    ∃ r, belongs r w ∧ groundRowCeiling A r := by
  let φ : Code 3 := belongsF 2 0 ⊓ allQ (allQ (impQ (graphAtF 1 3 4) (belongsF 4 2)))
  have he (v a : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w] v) a) ↔
      belongs a w ∧ ∀ k b, graphAt v k b → belongs b a := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_graphAt,realize_belongs]
    rfl
  obtain ⟨L,hL,hl⟩ := ground_uniformize A φ ![w] (by
    intro v hv
    have hf := (hA.2.2.2.2 v hv).1
    obtain ⟨r,hr,hh⟩ := hw.finite_values_bounded hA.1 hf
    exact ⟨r,(he v r).mpr ⟨hr,fun k b hkb => hh k b
      ((show functionOn v m from ⟨_,hf⟩).domain hkb) hkb⟩⟩)
  simp only [he] at hl
  obtain ⟨r,hr,h⟩ := hA.2.2.1.values_bounded hw (hL.bounded_by (fun v a ha => (hl v a ha).1))
  refine ⟨r,hr,?_⟩
  intro v hv k b hkb
  obtain ⟨a,ha,_⟩ := hL.entry hv
  exact (hw.member_ordinal hr).1 a (h v a hv ha) b ((hl v a ha).2 k b hkb)

theorem groundUltraWord.ceiling (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (hs : groundUltraWord Ω w L s) : ∃ r, belongs r w ∧ groundNodeCeiling s r := by
  obtain ⟨i,hi,hf⟩ := hs.1
  let φ : Code 4 := belongsF 3 0 ⊓ exQ (exQ (exQ
    (graphAtF 1 2 4 ⊓ (pairCodeF 4 5 6 ⊓ groundRowCeilingF 6 3))))
  have he (j a : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,s] j) a) ↔
      belongs a w ∧ ∃ e m A, graphAt s j e ∧ pairCode e m A ∧ groundRowCeiling A a := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
      realize_graphAt,realize_pairCode,realize_groundRowCeiling]
    rfl
  obtain ⟨D,hD,hd⟩ := ground_uniformize i φ ![w,s] (by
    intro j hj
    obtain ⟨e,heΩ,hje,_⟩ := hf.2 j hj
    obtain ⟨m,A,hp,hA⟩ := (hΩ e).mp heΩ
    obtain ⟨r,hr,hc⟩ := hA.ceiling hw
    exact ⟨r,(he j r).mpr ⟨hr,e,m,A,hje,hp,hc⟩⟩)
  simp only [he] at hd
  obtain ⟨r,hr,h⟩ := hw.finite_values_bounded hi (hD.bounded_by (fun j a ha => (hd j a ha).1))
  refine ⟨r,hr,?_⟩
  intro j e hje m A hp v hv k b hkb
  have hj := (show functionOn s i from ⟨_,hf⟩).domain hje
  obtain ⟨a,ha,_⟩ := hD.entry hj
  obtain ⟨_,e',m',A',hje',hp',hA⟩ := hd j a ha
  obtain rfl := hf.single hj hje hje'
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  exact (hw.member_ordinal hr).1 a (h j a hj ha) b (hA v hv k b hkb)

theorem groundUltraFull.tables (ht : groundUltraFull Ω w L t)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) :
    ∃ C F, groundNodeTables w t C F := by
  obtain ⟨C,hC,hc⟩ := ground_uniformize t (belongsF 2 0 ⊓ groundNodeCeilingF 1 2) ![w] (by
    intro s hs
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundNodeCeiling]
    exact ((ht s).mp hs).ceiling hw hΩ)
  simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundNodeCeiling] at hc
  let φ : Code 3 := belongsF 2 0 ⊓ exQ (functionOnF 1 3 ⊓ groundNodeLeftF 3 1 2)
  have he (s l : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w] s) l) ↔
      belongs l w ∧ ∃ i, functionOn s i ∧ groundNodeLeft i s l := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
      realize_functionOn,realize_groundNodeLeft]
    rfl
  obtain ⟨F,hF,hf⟩ := ground_uniformize t φ ![w] (by
    intro s hs
    obtain ⟨i,hi,hsf⟩ := ((ht s).mp hs).1
    have hson : functionOn s i := ⟨_,hsf⟩
    rcases hw.zero_or_successor hi with e|⟨j,_,hji⟩
    · exact ⟨i,(he s i).mpr ⟨hi,i,hson,.inl ⟨e,e⟩⟩⟩
    obtain ⟨e,heΩ,hje,_⟩ := hsf.2 j ((hji j).mpr (.inr rfl))
    obtain ⟨m,A,hp,hA⟩ := (hΩ e).mp heΩ
    exact ⟨m,(he s m).mpr ⟨hA.1,i,hson,.inr ⟨j,e,A,hji,hje,hp⟩⟩⟩)
  simp only [he] at hf
  refine ⟨C,F,hC.bounded_by (fun s r h => (hc s r h).1),
    hF.bounded_by (fun s l h => (hf s l h).1),fun s r h => (hc s r h).2,?_⟩
  rintro s l h i ⟨_,hsi⟩
  obtain ⟨j,⟨_,hsj⟩,hl⟩ := (hf s l h).2
  exact hsj.domain_unique hsi ▸ hl

end Michael.Internal
