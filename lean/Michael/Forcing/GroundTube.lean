module

public import Michael.Forcing.GroundBaire
public import Michael.Forcing.GroundUniformize

/-! # Finite tubes in an arbitrary ground structure -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundRectangle (V C U : M) : Prop :=
  ∀ x, belongs x V → ∀ f, belongs f C → graphAt U x f

def groundRectangleF (V C U : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) V.castSucc)
    (allQ (impQ (belongsF (Fin.last (n+1)) C.castSucc.castSucc)
      (graphAtF U.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))))))

theorem realize_groundRectangle (V C U : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRectangleF V C U).Realize e v ↔ groundRectangle (v V) (v C) (v U) := by
  simp only [groundRectangleF,groundRectangle,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundTubeCover (V K D : M) : Prop :=
  ∀ x, belongs x V → ∀ f, belongs f K → ∃ U, belongs U D ∧ graphAt U x f

def groundTubeCoverF (V K D : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) V.castSucc)
    (allQ (impQ (belongsF (Fin.last (n+1)) K.castSucc.castSucc)
      (exQ (belongsF (Fin.last (n+2)) D.castSucc.castSucc.castSucc ⊓
        graphAtF (Fin.last (n+2)) (Fin.last n).castSucc.castSucc
          (Fin.last (n+1)).castSucc)))))

theorem realize_groundTubeCover (V K D : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundTubeCoverF V K D).Realize e v ↔ groundTubeCover (v V) (v K) (v D) := by
  simp only [groundTubeCoverF,groundTubeCover,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

def groundTubeNeighbour (V C x T F : M) : Prop :=
  belongs V T ∧ belongs x V ∧ ∃ U, belongs U F ∧ groundRectangle V C U

def groundTubeNeighbourF (V C x T F : Fin n) : Code n :=
  belongsF V T ⊓ (belongsF x V ⊓ exQ (belongsF (Fin.last n) F.castSucc ⊓
    groundRectangleF V.castSucc C.castSucc (Fin.last n)))

theorem realize_groundTubeNeighbour (V C x T F : Fin n)
    (e : Empty → M) (v : Fin n → M) :
    (groundTubeNeighbourF V C x T F).Realize e v ↔
      groundTubeNeighbour (v V) (v C) (v x) (v T) (v F) := by
  simp only [groundTubeNeighbourF,groundTubeNeighbour,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_groundRectangle,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X T B P F K x : M}

theorem ground_compact_tube (hw : omegaSet w) (ht : topology X T)
    (hk : baireCompact K B w) (hKB : isSubset K B)
    (hop : ∀ U, belongs U F → productOpen U P X T B w)
    (hcov : ∀ f, belongs f K → ∃ U, belongs U F ∧ graphAt U x f)
    (hx : belongs x X) :
    ∃ V, belongs V T ∧ belongs x V ∧
      ∃ D, isSubset D F ∧ groundFinite D w ∧ groundTubeCover V K D := by
  obtain ⟨Q,hQ⟩ := ground_powerset B
  let φ : Code 6 := baireOpenF 5 0 1 ⊓ exQ (groundTubeNeighbourF 6 5 2 3 4)
  obtain ⟨R,hR⟩ := ground_separate Q φ ![B,w,x,T,F]
  have hr (C : M) : belongs C R ↔
      baireOpen C B w ∧ ∃ V, groundTubeNeighbour V C x T F := by
    have h := hR C
    simp only [φ,BoundedFormula.realize_inf,exQ,BoundedFormula.realize_ex,
      realize_baireOpen,realize_groundTubeNeighbour] at h
    change belongs C R ↔ belongs C Q ∧ baireOpen C B w ∧
      ∃ V, groundTubeNeighbour V C x T F at h
    exact h.trans ⟨And.right,fun hc => ⟨(hQ C).mpr hc.1.1,hc⟩⟩
  have hRK : covers K R := by
    intro f hf
    obtain ⟨U,hUF,hxf⟩ := hcov f hf
    obtain ⟨V,hVT,hxV,m,hm,hrect⟩ := (hop U hUF).2 x hx f (hKB f hf) hxf
    obtain ⟨C,hC,_⟩ := ground_cylinder B f m
    refine ⟨C,(hr C).mpr ⟨hC.open hm,V,hVT,hxV,U,hUF,?_⟩,
      (hC f).mpr ⟨hKB f hf,samePrefix.refl f m⟩⟩
    intro y hy g hg
    obtain ⟨hgB,hfg⟩ := (hC g).mp hg
    exact hrect y hy g hgB hfg
  obtain ⟨E,hER,hEf,hEK⟩ := hk R (fun C hC => ((hr C).mp hC).1) hRK
  obtain ⟨G,hG,hG'⟩ := ground_uniformize E (groundTubeNeighbourF 4 3 0 1 2)
    ![x,T,F] (by
      intro C hC
      obtain ⟨V,hV⟩ := ((hr C).mp (hER C hC)).2
      exact ⟨V,(realize_groundTubeNeighbour _ _ _ _ _ _ _).mpr hV⟩)
  have hg (C V : M) (hCV : graphAt G C V) : groundTubeNeighbour V C x T F :=
    (realize_groundTubeNeighbour _ _ _ _ _ _ _).mp (hG' C V hCV)
  let ψ : Code 4 := belongsF 3 1 ⊓ exQ (graphAtF 0 2 4 ⊓ groundRectangleF 4 2 3)
  obtain ⟨H,hH,hH'⟩ := ground_uniformize E ψ ![G,F] (by
    intro C hC
    obtain ⟨V,hCV,_⟩ := hG.entry hC
    obtain ⟨U,hUF,hVU⟩ := (hg C V hCV).2.2
    refine ⟨U,?_⟩
    simp only [ψ,BoundedFormula.realize_inf,exQ,BoundedFormula.realize_ex,
      realize_belongs,realize_graphAt,realize_groundRectangle]
    exact ⟨hUF,V,hCV,hVU⟩)
  have hh (C U : M) (hCU : graphAt H C U) :
      belongs U F ∧ ∃ V, graphAt G C V ∧ groundRectangle V C U := by
    have h := hH' C U hCU
    simp only [ψ,BoundedFormula.realize_inf,exQ,BoundedFormula.realize_ex,
      realize_belongs,realize_graphAt,realize_groundRectangle] at h
    exact h
  obtain ⟨A,hA,_⟩ := hG.range
  obtain ⟨D,hD,_⟩ := hH.range
  have hAf : groundFinite A w := (groundFinite_iff_finiteSet E w).mpr hEf |>.image (hG.onto hA)
  have hDf : groundFinite D w := (groundFinite_iff_finiteSet E w).mpr hEf |>.image (hH.onto hD)
  have hAT : isSubset A T := by
    intro V hV
    obtain ⟨C,hCV⟩ := (hA V).mp hV
    exact (hg C V hCV).1
  obtain ⟨V,hVT,hV⟩ := ground_topology_finite_intersection hw ht hAf hAT
  refine ⟨V,hVT,(hV x).mpr ⟨hx,?_⟩,D,?_,hDf,?_⟩
  · intro W hW
    obtain ⟨C,hCW⟩ := (hA W).mp hW
    exact (hg C W hCW).2.1
  · intro U hU
    obtain ⟨C,hCU⟩ := (hD U).mp hU
    exact (hh C U hCU).1
  · intro y hy f hf
    obtain ⟨C,hCE,hfC⟩ := hEK f hf
    obtain ⟨U,hCU,_⟩ := hH.entry hCE
    obtain ⟨_,W,hCW,hWU⟩ := hh C U hCU
    exact ⟨U,(hD U).mpr ⟨C,hCU⟩,
      hWU y (((hV y).mp hy).2 W ((hA W).mpr ⟨C,hCW⟩)) f hfC⟩

end Michael.Internal
