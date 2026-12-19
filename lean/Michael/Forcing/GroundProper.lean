module

public import Michael.Forcing.GroundMasterCapture
public import Michael.Forcing.GroundSkolem

/-!
# Properness witnessed by operations on finite tuples

The parameter set includes the conditions and all dense subsets.
It may be enlarged to accommodate auxiliary data. One internal
relation specifies the countably many outputs on each finite tuple.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R w U q V E : M}

def groundMasterOn (P R U q : M) : Prop :=
  ∀ D, belongs D U → groundDense P R D → ∀ r, graphAt R r q →
    ∃ d, belongs d U ∧ belongs d D ∧ groundCompatible R r d

def groundMasterOnF (P R U q : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let D := (Fin.last n).castSucc.castSucc
  let r := (Fin.last (n+1)).castSucc
  let d := Fin.last (n+2)
  allQ (impQ (belongsF (Fin.last n) U.castSucc)
    (impQ (groundDenseF P.castSucc R.castSucc (Fin.last n))
      (allQ (impQ (graphAtF R.castSucc.castSucc (Fin.last (n+1)) q.castSucc.castSucc)
        (exQ (belongsF d (l U) ⊓ (belongsF d D ⊓ groundCompatibleF (l R) r d)))))))

theorem realize_groundMasterOn (P R U q : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundMasterOnF P R U q).Realize a v ↔ groundMasterOn (v P) (v R) (v U) (v q) := by
  simp only [groundMasterOnF,groundMasterOn,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs,realize_groundDense,realize_groundCompatible,
    Fin.snoc_castSucc,Fin.snoc_last]

def groundParameters (P R A : M) : Prop :=
  isSubset P A ∧ ∀ D, groundDense P R D → belongs D A

def groundParametersF (P R A : Fin n) : Code n :=
  isSubsetF P A ⊓ allQ (impQ (groundDenseF P.castSucc R.castSucc (Fin.last n))
    (belongsF (Fin.last n) A.castSucc))

theorem realize_groundParameters (P R A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundParametersF P R A).Realize a v ↔ groundParameters (v P) (v R) (v A) := by
  simp only [groundParametersF,groundParameters,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_isSubset,
    realize_belongs,realize_groundDense,Fin.snoc_castSucc,Fin.snoc_last]

def groundProperOn (P R w A F : M) : Prop :=
  ∀ U, isSubset U A → embeds U w → groundOpClosed w F U →
    ∀ p, belongs p P → belongs p U → ∃ q, graphAt R q p ∧ groundMasterOn P R U q

def groundProperOnF (P R w A F : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let U := Fin.last n
  let p := Fin.last (n+1)
  let q := Fin.last (n+2)
  allQ (impQ (isSubsetF U A.castSucc) (impQ (embedsF U w.castSucc)
    (impQ (groundOpClosedF w.castSucc F.castSucc U)
      (allQ (impQ (belongsF p P.castSucc.castSucc) (impQ (belongsF p U.castSucc)
        (exQ (graphAtF (l R) q p.castSucc ⊓
          groundMasterOnF (l P) (l R) U.castSucc.castSucc q))))))))

theorem realize_groundProperOn (P R w A F : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundProperOnF P R w A F).Realize a v ↔
      groundProperOn (v P) (v R) (v w) (v A) (v F) := by
  simp only [groundProperOnF,groundProperOn,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs,realize_isSubset,realize_embeds,realize_groundOpClosed,
    realize_groundMasterOn,Fin.snoc_castSucc,Fin.snoc_last]

def groundProper (P R w : M) : Prop :=
  ∃ A F, groundParameters P R A ∧ groundOpSmall w A F ∧ groundProperOn P R w A F

def groundProperF (P R w : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let A := (Fin.last n).castSucc
  let F := Fin.last (n+1)
  exQ (exQ (groundParametersF (l P) (l R) A ⊓ (groundOpSmallF (l w) A F ⊓
    groundProperOnF (l P) (l R) (l w) A F)))

theorem realize_groundProper (P R w : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundProperF P R w).Realize a v ↔ groundProper (v P) (v R) (v w) := by
  simp only [groundProperF,groundProper,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundParameters,realize_groundOpSmall,
    realize_groundProperOn,Fin.snoc_castSucc,Fin.snoc_last]

theorem groundMasterOn.master (hm : groundMasterOn P R U q)
    (he : groundDenseFamily P R E) (hs : isSubset E U) : groundMaster R U E q :=
  fun D hd => hm D (hs _ hd) (he D hd)

theorem groundMaster.on (hm : groundMaster R V E q) (hv : isSubset V U)
    (he : ∀ D, belongs D U → groundDense P R D → belongs D E) : groundMasterOn P R U q := by
  intro D hd hD r hr
  obtain ⟨d,hd',hdD,hc⟩ := hm D (he _ hd hD) r hr
  exact ⟨d,hv _ hd',hdD,hc⟩

theorem ground_dense_sets [M ⊨ ZFC.theory] (P R : M) :
    ∃ D, ∀ d, belongs d D ↔ groundDense P R d := by
  obtain ⟨H,hH⟩ := ground_powerset P
  obtain ⟨D,hD⟩ := ground_separate H (groundDenseF 0 1 2) ![P,R]
  refine ⟨D,fun d => ?_⟩
  rw [hD,realize_groundDense]
  exact ⟨And.right,fun h => ⟨(hH d).mpr h.1,h⟩⟩

theorem ground_parameters [M ⊨ ZFC.theory] (P R : M) :
    ∃ A, groundParameters P R A ∧ ∀ d, belongs d A ↔ belongs d P ∨ groundDense P R d := by
  obtain ⟨D,hD⟩ := ground_dense_sets P R
  obtain ⟨A,hA⟩ := ground_union₂ P D
  simp only [hD] at hA
  exact ⟨A,⟨fun p hp => (hA p).mpr (.inl hp),fun d hd => (hA d).mpr (.inr hd)⟩,hA⟩

end Michael.Internal
