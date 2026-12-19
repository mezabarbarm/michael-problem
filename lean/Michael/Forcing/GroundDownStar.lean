module

public import Michael.Forcing.GroundConeCompact
public import Michael.Forcing.GroundSigmaCompact

/-! # An internal countable compact decomposition of eventual downward closures -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundDownStar (D K B w : M) : Prop :=
  ∀ z, belongs z D ↔ belongs z B ∧ ∃ y, belongs y K ∧ groundEventuallyLE z y w

def groundDownStarF (D K B w : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (belongsF (Fin.last n) B.castSucc ⊓ exQ
      (belongsF (Fin.last (n+1)) K.castSucc.castSucc ⊓
        groundEventuallyLEF (Fin.last n).castSucc (Fin.last (n+1)) w.castSucc.castSucc)))

theorem realize_groundDownStar (D K B w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundDownStarF D K B w).Realize e v ↔ groundDownStar (v D) (v K) (v B) (v w) := by
  simp only [groundDownStarF,groundDownStar,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_inf,realize_belongs,realize_groundEventuallyLE,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {D K B w : M}

theorem ground_down_star (K B w : M) : ∃! D, groundDownStar D K B w := by
  obtain ⟨D,hD⟩ := ground_separate B
    (exQ (belongsF 3 0 ⊓ groundEventuallyLEF 2 3 1)) ![K,w]
  have hd : groundDownStar D K B w := by
    intro z
    simp only [hD,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_groundEventuallyLE]
    rfl
  exact ⟨D,hd,fun E he => extensionality fun z => (he z).trans (hd z).symm⟩

theorem groundDownStar.pieces (h : groundDownStar D K B w) (hk : baireCompact K B w)
    (hw : omegaSet w) (hB : baireSpace B w) (hKB : isSubset K B) :
    ∃ I H, embeds I w ∧ functionOn H I ∧
      (∀ i, belongs i I → ∀ A, graphAt H i A →
        isSubset A D ∧ isSubset A B ∧ baireCompact A B w) ∧
      ∀ z, belongs z D → ∃ i, belongs i I ∧ ∃ A, graphAt H i A ∧ belongs z A := by
  obtain ⟨I,hI,_⟩ := ground_product w w
  let φ : Code 5 := exQ (exQ (pairCodeF 3 5 6 ⊓ groundConePieceF 4 0 1 2 5 6))
  have hφ (i A : M) : φ.Realize default (Fin.snoc (Fin.snoc ![K,B,w] i) A) ↔
      ∃ N k, pairCode i N k ∧ groundConePiece A K B w N k := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_pairCode,realize_groundConePiece]
    rfl
  obtain ⟨Y,H,hH,hH'⟩ := ground_function I φ ![K,B,w] (by
    intro i hi
    obtain ⟨N,_,k,_,hpair⟩ := (hI i).mp hi
    obtain ⟨A,hA,hu⟩ := ground_cone_piece K B w N k
    refine ⟨A,(hφ i A).mpr ⟨N,k,hpair,hA⟩,?_⟩
    intro E he
    obtain ⟨N',k',hpair',hE⟩ := (hφ i E).mp he
    obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
    exact hu E hE)
  have hHon : functionOn H I := ⟨Y,hH.1⟩
  have hh (i A : M) (hiA : graphAt H i A) :
      ∃ N, belongs N w ∧ ∃ k, belongs k w ∧ pairCode i N k ∧ groundConePiece A K B w N k := by
    have hi := hHon.domain hiA
    obtain ⟨N,hN,k,hk',hpair⟩ := (hI i).mp hi
    obtain ⟨N',k',hpair',hA⟩ := (hφ i A).mp ((hH' i hi A).mp hiA)
    obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
    exact ⟨_,hN,_,hk',hpair,hA⟩
  refine ⟨I,H,embeds_pairs_omega hw (fun i hi => (hI i).mp hi),hHon,?_,?_⟩
  · intro i _ A hiA
    obtain ⟨N,hN,k,hkw,_,hA⟩ := hh i A hiA
    refine ⟨?_,fun z hz => ((hA z).mp hz).1,hA.compact hk hw hB hKB hN hkw⟩
    intro z hz
    obtain ⟨hzB,_,y,hy,hzy⟩ := (hA z).mp hz
    exact (h z).mpr ⟨hzB,y,hy,N,hN,hzy⟩
  · intro z hz
    obtain ⟨hzB,y,hy,N,hN,hzy⟩ := (h z).mp hz
    have hzf := (hB z).mp hzB
    obtain ⟨k,hkw,hbound⟩ := (groundFinite.omega_member hN).values_bounded_on hw hzf
      (hw.transitive N hN)
    obtain ⟨i,hpair⟩ := pairCode_exists N k
    have hi := (hI i).mpr ⟨N,hN,k,hkw,hpair⟩
    obtain ⟨A,hiA,_⟩ := hHon.entry hi
    obtain ⟨N',_,k',_,hpair',hA⟩ := hh i A hiA
    obtain ⟨rfl,rfl⟩ := hpair.inj hpair'
    exact ⟨i,hi,A,hiA,(hA z).mpr
      ⟨hzB,fun j hj a hja => hbound j a hj hja,y,hy,hzy⟩⟩

theorem groundDownStar.subcovers (h : groundDownStar D K B w) (hk : baireCompact K B w)
    (hw : omegaSet w) (hB : baireSpace B w) (hKB : isSubset K B)
    {X T P Q F : M} (ht : topology X T) (hX : lindelof X T w)
    (hQ : cartesian Q X D) (hcov : covers Q F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w) :
    ∃ E, isSubset E F ∧ embeds E w ∧ covers Q E := by
  obtain ⟨I,H,hi,hH,hpieces,hD⟩ := h.pieces hk hw hB hKB
  exact ground_sigma_compact_subcovers hw ht hX hi hH hpieces hD hQ hcov hop

end Michael.Internal
