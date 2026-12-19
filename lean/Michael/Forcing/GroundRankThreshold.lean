module

public import Michael.Forcing.GroundFiniteCompact

/-! # Least ordinal thresholds for the eventual cones of real functions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLowerCover (V α X B w z : M) : Prop :=
  ∀ x, belongs x X → ∀ f, belongs f B → groundEventuallyLE f z w →
    ∃ i, belongs i α ∧ ∃ U, graphAt V i U ∧ graphAt U x f

def groundLowerCoverF (V α X B w z : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let x := (Fin.last n).castSucc.castSucc.castSucc
  let f := (Fin.last (n+1)).castSucc.castSucc
  let i := (Fin.last (n+2)).castSucc
  let U := Fin.last (n+3)
  allQ (impQ (belongsF (Fin.last n) X.castSucc)
    (allQ (impQ (belongsF (Fin.last (n+1)) B.castSucc.castSucc)
      (impQ (groundEventuallyLEF (Fin.last (n+1)) z.castSucc.castSucc w.castSucc.castSucc)
        (exQ (belongsF (Fin.last (n+2)) α.castSucc.castSucc.castSucc ⊓
          exQ (graphAtF (l V) i U ⊓ graphAtF U x f)))))))

theorem realize_groundLowerCover (V α X B w z : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundLowerCoverF V α X B w z).Realize e v ↔
      groundLowerCover (v V) (v α) (v X) (v B) (v w) (v z) := by
  simp only [groundLowerCoverF,groundLowerCover,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundEventuallyLE,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRankEntry (V κ X B w z α : M) : Prop :=
  belongs α κ ∧ groundLowerCover V α X B w z ∧
    ∀ β, belongs β α → ¬groundLowerCover V β X B w z

def groundRankEntryF (V κ X B w z α : Fin n) : Code n :=
  belongsF α κ ⊓ (groundLowerCoverF V α X B w z ⊓ allQ
    (impQ (belongsF (Fin.last n) α.castSucc)
      (notQ (groundLowerCoverF V.castSucc (Fin.last n) X.castSucc B.castSucc
        w.castSucc z.castSucc))))

theorem realize_groundRankEntry (V κ X B w z α : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRankEntryF V κ X B w z α).Realize e v ↔
      groundRankEntry (v V) (v κ) (v X) (v B) (v w) (v z) (v α) := by
  simp only [groundRankEntryF,groundRankEntry,allQ,impQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    BoundedFormula.realize_inf,realize_belongs,realize_groundLowerCover,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {V κ X B w z α β : M}

theorem ground_rank_entry (hκ : ordinalSet κ)
    (h : ∃ α, belongs α κ ∧ groundLowerCover V α X B w z) :
    ∃! α, groundRankEntry V κ X B w z α := by
  obtain ⟨A,hA⟩ := ground_separate κ (groundLowerCoverF 0 5 1 2 3 4) ![V,X,B,w,z]
  have ha (α : M) : belongs α A ↔ belongs α κ ∧ groundLowerCover V α X B w z := by
    simp only [hA,realize_groundLowerCover]
    rfl
  obtain ⟨α,hα,hmin⟩ := ground_minimal (by
    obtain ⟨β,hβ,hcover⟩ := h
    exact ⟨β,(ha β).mpr ⟨hβ,hcover⟩⟩)
  obtain ⟨hα,hcover⟩ := (ha α).mp hα
  have least : ∀ β, belongs β α → ¬groundLowerCover V β X B w z :=
    fun β hβα hb => hmin β hβα ((ha β).mpr ⟨hκ.1 α hα β hβα,hb⟩)
  refine ⟨α,⟨hα,hcover,least⟩,fun β hβ => ?_⟩
  rcases ground_ordinal_compare (hκ.member hβ.1) (hκ.member hα) with h | h | h
  · exact (least β h hβ.2.1).elim
  · exact h
  · exact (hβ.2.2 α h hcover).elim

theorem ground_rank_threshold (hκ : ordinalSet κ)
    (hb : ∀ z, belongs z B → ∃ α, belongs α κ ∧ groundLowerCover V α X B w z) :
    ∃ R, functionGraph R B κ ∧ ∀ z, belongs z B → ∀ α,
      graphAt R z α ↔ groundRankEntry V κ X B w z α := by
  exact ground_definable_function B κ (groundRankEntryF 0 1 2 3 4 5 6) ![V,κ,X,B,w]
    (groundRankEntry V κ X B w) (fun _ _ => realize_groundRankEntry _ _ _ _ _ _ _ _ _)
    (fun z hz => ground_rank_entry hκ (hb z hz)) (fun _ _ _ h => h.1)

omit [M ⊨ ZFC.theory] in
theorem groundLowerCover.mono (h : groundLowerCover V α X B w z) (hab : isSubset α β) :
    groundLowerCover V β X B w z := by
  intro x hx f hf hfz
  obtain ⟨i,hi,U,hiU,hUxf⟩ := h x hx f hf hfz
  exact ⟨i,hab i hi,U,hiU,hUxf⟩

theorem groundRankEntry.le_of_cover (h : groundRankEntry V κ X B w z α)
    (hκ : ordinalSet κ) (hβ : belongs β κ) (hc : groundLowerCover V β X B w z) :
    isSubset α β := by
  apply ((hκ.member h.1).subset_iff_le (hκ.member hβ)).mpr
  rcases ground_ordinal_compare (hκ.member h.1) (hκ.member hβ) with e | e | e
  · exact .inl e
  · exact .inr e
  · exact (h.2.2 β e hc).elim

theorem groundRankEntry.monotone (h : groundRankEntry V κ X B w z α)
    (hκ : ordinalSet κ) (hw : omegaSet w) (hz : functionGraph z w w)
    {y : M} (hy : groundRankEntry V κ X B w y β) (hzy : groundEventuallyLE z y w) :
    isSubset α β := by
  apply h.le_of_cover hκ hy.1
  intro x hx f hf hfz
  exact hy.2.1 x hx f hf (hfz.trans hw hz hzy)

end Michael.Internal
