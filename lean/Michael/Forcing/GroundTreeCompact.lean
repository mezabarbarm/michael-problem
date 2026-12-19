module

public import Michael.Forcing.GroundFilterConvergence

/-! # Compact sets of branches of trees with internally finite levels -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundBranches (K B w T : M) : Prop :=
  ∀ f, belongs f K ↔ belongs f B ∧ ∀ m, belongs m w →
    ∃ s, belongs s T ∧ functionGraph s m w ∧ isSubset s f

def groundBranchesF (K B w T : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) K.castSucc)
    (belongsF (Fin.last n) B.castSucc ⊓ allQ
      (impQ (belongsF (Fin.last (n+1)) w.castSucc.castSucc)
        (exQ (belongsF (Fin.last (n+2)) T.castSucc.castSucc.castSucc ⊓
          (functionGraphF (Fin.last (n+2)) (Fin.last (n+1)).castSucc
            w.castSucc.castSucc.castSucc ⊓
          isSubsetF (Fin.last (n+2)) (Fin.last n).castSucc.castSucc))))))

theorem realize_groundBranches (K B w T : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundBranchesF K B w T).Realize e v ↔ groundBranches (v K) (v B) (v w) (v T) := by
  simp only [groundBranchesF,groundBranches,allQ,exQ,iffQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_iff,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,
    realize_functionGraph,realize_isSubset,Fin.snoc_last,Fin.snoc_castSucc]

def groundTreeLevel (D T m w : M) : Prop :=
  ∀ s, belongs s D ↔ belongs s T ∧ functionGraph s m w

def groundTreeLevelF (D T m w : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (belongsF (Fin.last n) T.castSucc ⊓
      functionGraphF (Fin.last n) m.castSucc w.castSucc))

theorem realize_groundTreeLevel (D T m w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundTreeLevelF D T m w).Realize e v ↔ groundTreeLevel (v D) (v T) (v m) (v w) := by
  simp only [groundTreeLevelF,groundTreeLevel,allQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_inf,
    realize_belongs,realize_functionGraph,Fin.snoc_last,Fin.snoc_castSucc]

def groundFiniteLevels (T w : M) : Prop :=
  ∀ m, belongs m w → ∃ D, groundTreeLevel D T m w ∧ groundFinite D w

def groundFiniteLevelsF (T w : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) w.castSucc)
    (exQ (groundTreeLevelF (Fin.last (n+1)) T.castSucc.castSucc
      (Fin.last n).castSucc w.castSucc.castSucc ⊓
      groundFiniteF (Fin.last (n+1)) w.castSucc.castSucc)))

theorem realize_groundFiniteLevels (T w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFiniteLevelsF T w).Realize e v ↔ groundFiniteLevels (v T) (v w) := by
  simp only [groundFiniteLevelsF,groundFiniteLevels,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_groundTreeLevel,realize_groundFinite,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {K B w T f g s m : M}

theorem samePrefix.subset_graph (h : samePrefix f g m) (hs : functionGraph s m w)
    (hsg : isSubset s g) : isSubset s f := by
  intro p hp
  obtain ⟨i,hi,a,_,hpair⟩ := hs.1 p hp
  exact (graphAt_iff hpair f).mp ((h i hi a).mpr ⟨p,hsg p hp,hpair⟩)

theorem ground_branches (B w T : M) : ∃! K, groundBranches K B w T := by
  let φ : Code 3 := allQ (impQ (belongsF 3 0)
    (exQ (belongsF 4 1 ⊓ (functionGraphF 4 3 0 ⊓ isSubsetF 4 2))))
  obtain ⟨K,hK⟩ := ground_separate B φ ![w,T]
  have hk : groundBranches K B w T := by
    intro f
    simp only [hK,φ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,
      realize_functionGraph,realize_isSubset]
    rfl
  exact ⟨K,hk,fun D hd => extensionality fun f => (hd f).trans (hk f).symm⟩

theorem ground_tree_level (T m w : M) : ∃! D, groundTreeLevel D T m w := by
  obtain ⟨D,hD⟩ := ground_separate T (functionGraphF 2 0 1) ![m,w]
  have hd : groundTreeLevel D T m w := by
    intro s
    simp only [hD,realize_functionGraph]
    rfl
  exact ⟨D,hd,fun E he => extensionality fun s => (he s).trans (hd s).symm⟩

theorem groundBranches.closed (h : groundBranches K B w T) : groundPrefixClosed K B w := by
  intro f hf happrox
  refine (h f).mpr ⟨hf,fun m hm => ?_⟩
  obtain ⟨g,hg,hfg⟩ := happrox m hm
  obtain ⟨s,hsT,hs,hsg⟩ := ((h g).mp hg).2 m hm
  exact ⟨s,hsT,hs,hfg.subset_graph hs hsg⟩

theorem groundBranches.coordinateFinite (h : groundBranches K B w T)
    (hw : omegaSet w) (hB : baireSpace B w) (hfinite : groundFiniteLevels T w) :
    groundCoordinateFinite K w := by
  intro i hi
  obtain ⟨m,hm,hstep⟩ := hw.1.2 i hi
  have him : belongs i m := (hstep i).mpr (.inr rfl)
  obtain ⟨D,hD,hDf⟩ := hfinite m hm
  obtain ⟨E,hE,hE'⟩ := ground_definable_function D w (graphAtF 1 0 2) ![i]
    (fun s a => graphAt s i a) (fun _ _ => realize_graphAt _ _ _ _ _)
    (fun s hs => by
      obtain ⟨a,_,ha,hu⟩ := ((hD s).mp hs).2.2 i him
      exact ⟨a,ha,hu⟩)
    (fun s hs a hsa => ((hD s).mp hs).2.value him hsa)
  obtain ⟨A,hA,_⟩ := (show functionOn E D from ⟨w,hE⟩).range
  refine ⟨A,hDf.image ((show functionOn E D from ⟨w,hE⟩).onto hA),?_⟩
  intro g hg a hga
  obtain ⟨hgB,hbranch⟩ := (h g).mp hg
  obtain ⟨s,hsT,hs,hsg⟩ := hbranch m hm
  have hsD := (hD s).mpr ⟨hsT,hs⟩
  obtain ⟨b,_,hsb,_⟩ := hs.2 i him
  have hgb : graphAt g i b := by
    obtain ⟨p,hp,hpair⟩ := hsb
    exact ⟨p,hsg p hp,hpair⟩
  obtain rfl := ((hB g).mp hgB).single hi hgb hga
  exact (hA _).mpr ⟨s,(hE' s hsD _).mpr hsb⟩

theorem groundBranches.compact (h : groundBranches K B w T)
    (hw : omegaSet w) (hB : baireSpace B w) (hfinite : groundFiniteLevels T w) :
    baireCompact K B w :=
  h.closed.compact hw hB (fun f hf => ((h f).mp hf).1)
    (h.coordinateFinite hw hB hfinite)

end Michael.Internal
