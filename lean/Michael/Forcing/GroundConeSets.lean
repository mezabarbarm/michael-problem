module

public import Michael.Forcing.GroundRealRelations

/-! # Bounded pieces of eventual downward closures inside the ground model -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundPrefixBound (z N k : M) : Prop :=
  ∀ i, belongs i N → ∀ a, graphAt z i a → belongs a k

def groundPrefixBoundF (z N k : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) N.castSucc)
    (allQ (impQ (graphAtF z.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
      (belongsF (Fin.last (n+1)) k.castSucc.castSucc))))

theorem realize_groundPrefixBound (z N k : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundPrefixBoundF z N k).Realize e v ↔ groundPrefixBound (v z) (v N) (v k) := by
  simp only [groundPrefixBoundF,groundPrefixBound,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs,
    realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundConePiece (D K B w N k : M) : Prop :=
  ∀ z, belongs z D ↔ belongs z B ∧ groundPrefixBound z N k ∧
    ∃ y, belongs y K ∧ groundLeFrom z y N w

def groundConePieceF (D K B w N k : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (belongsF (Fin.last n) B.castSucc ⊓
      (groundPrefixBoundF (Fin.last n) N.castSucc k.castSucc ⊓
        exQ (belongsF (Fin.last (n+1)) K.castSucc.castSucc ⊓
          groundLeFromF (Fin.last n).castSucc (Fin.last (n+1))
            N.castSucc.castSucc w.castSucc.castSucc))))

theorem realize_groundConePiece (D K B w N k : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundConePieceF D K B w N k).Realize e v ↔
      groundConePiece (v D) (v K) (v B) (v w) (v N) (v k) := by
  simp only [groundConePieceF,groundConePiece,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_groundPrefixBound,realize_groundLeFrom,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundViolation (D B z N m : M) : Prop :=
  ∀ y, belongs y D ↔ belongs y B ∧ ∃ i, belongs i m ∧ ¬belongs i N ∧
    ∃ a b, graphAt z i a ∧ graphAt y i b ∧ ¬isSubset a b

def groundViolationF (D B z N m : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let y := (Fin.last n).castSucc.castSucc.castSucc
  let i := (Fin.last (n+1)).castSucc.castSucc
  let a := (Fin.last (n+2)).castSucc
  let b := Fin.last (n+3)
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (belongsF (Fin.last n) B.castSucc ⊓ exQ
      (belongsF (Fin.last (n+1)) m.castSucc.castSucc ⊓
        (notQ (belongsF (Fin.last (n+1)) N.castSucc.castSucc) ⊓
          exQ (exQ (graphAtF (l z) i a ⊓ (graphAtF y i b ⊓ notQ (isSubsetF a b))))))))

theorem realize_groundViolation (D B z N m : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundViolationF D B z N m).Realize e v ↔
      groundViolation (v D) (v B) (v z) (v N) (v m) := by
  simp only [groundViolationF,groundViolation,allQ,exQ,iffQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,BoundedFormula.realize_not,realize_belongs,
    realize_graphAt,realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {D B z N m w E l : M}

theorem ground_cone_piece (K B w N k : M) : ∃! D, groundConePiece D K B w N k := by
  let φ : Code 5 := groundPrefixBoundF 4 2 3 ⊓
    exQ (belongsF 5 0 ⊓ groundLeFromF 4 5 2 1)
  obtain ⟨D,hD⟩ := ground_separate B φ ![K,w,N,k]
  have hd : groundConePiece D K B w N k := by
    intro z
    simp only [hD,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_groundPrefixBound,realize_groundLeFrom]
    rfl
  exact ⟨D,hd,fun E he => extensionality fun z => (he z).trans (hd z).symm⟩

theorem ground_violation (B z N m : M) : ∃! D, groundViolation D B z N m := by
  let φ : Code 4 := exQ (belongsF 4 2 ⊓ (notQ (belongsF 4 1) ⊓
    exQ (exQ (graphAtF 0 4 5 ⊓ (graphAtF 3 4 6 ⊓ notQ (isSubsetF 5 6))))))
  obtain ⟨D,hD⟩ := ground_separate B φ ![z,N,m]
  have hd : groundViolation D B z N m := by
    intro y
    simp only [hD,φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_not,realize_belongs,realize_graphAt,realize_isSubset]
    rfl
  exact ⟨D,hd,fun E he => extensionality fun y => (he y).trans (hd y).symm⟩

omit [M ⊨ ZFC.theory] in
theorem groundViolation.open (h : groundViolation D B z N m) (hm : belongs m w) :
    baireOpen D B w := by
  refine ⟨fun y hy => ((h y).mp hy).1,fun y hy => ⟨m,hm,fun f hf hyf => ?_⟩⟩
  obtain ⟨_,i,hi,hin,a,b,hza,hyb,hn⟩ := (h y).mp hy
  exact (h f).mpr ⟨hf,i,hi,hin,a,b,hza,(hyf i hi b).mp hyb,hn⟩

omit [M ⊨ ZFC.theory] in
theorem groundViolation.mono (h : groundViolation D B z N m)
    (h' : groundViolation E B z N l) (hml : isSubset m l) : isSubset D E := by
  intro y hy
  obtain ⟨hyB,i,hi,hin,a,b,hza,hyb,hn⟩ := (h y).mp hy
  exact (h' y).mpr ⟨hyB,i,hml i hi,hin,a,b,hza,hyb,hn⟩

end Michael.Internal
