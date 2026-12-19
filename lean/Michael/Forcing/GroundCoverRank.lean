module

public import Michael.Forcing.GroundRankAttainment

/-! # The internal rank associated with an ordinal-indexed product cover -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundRankMonotone (R B w : M) : Prop :=
  ∀ x, belongs x B → ∀ y, belongs y B → groundEventuallyLE x y w →
    ∀ α β, graphAt R x α → graphAt R y β → isSubset α β

def groundRankMonotoneF (R B w : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let x := (Fin.last n).castSucc.castSucc.castSucc
  let y := (Fin.last (n+1)).castSucc.castSucc
  let α := (Fin.last (n+2)).castSucc
  let β := Fin.last (n+3)
  allQ (impQ (belongsF (Fin.last n) B.castSucc)
    (allQ (impQ (belongsF (Fin.last (n+1)) B.castSucc.castSucc)
      (impQ (groundEventuallyLEF (Fin.last n).castSucc (Fin.last (n+1)) w.castSucc.castSucc)
        (allQ (allQ (impQ (graphAtF (l R) x α)
          (impQ (graphAtF (l R) y β) (isSubsetF α β)))))))))

theorem realize_groundRankMonotone (R B w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRankMonotoneF R B w).Realize e v ↔ groundRankMonotone (v R) (v B) (v w) := by
  simp only [groundRankMonotoneF,groundRankMonotone,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs,
    realize_graphAt,realize_isSubset,realize_groundEventuallyLE,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRankCofinal (R B κ : M) : Prop :=
  ∀ α, belongs α κ → ∃ z, belongs z B ∧ ∃ β, graphAt R z β ∧ belongs α β

def groundRankCofinalF (R B κ : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) κ.castSucc)
    (exQ (belongsF (Fin.last (n+1)) B.castSucc.castSucc ⊓
      exQ (graphAtF R.castSucc.castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2)) ⊓
        belongsF (Fin.last n).castSucc.castSucc (Fin.last (n+2))))))

theorem realize_groundRankCofinal (R B κ : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRankCofinalF R B κ).Realize e v ↔ groundRankCofinal (v R) (v B) (v κ) := by
  simp only [groundRankCofinalF,groundRankCofinal,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRankCompact (R B w κ : M) : Prop :=
  ∀ K, isSubset K B → baireCompact K B w → ∃ δ, belongs δ κ ∧ groundImageSup R K δ ∧
    ∃ D, isSubset D K ∧ embeds D w ∧ groundImageSup R D δ

def groundRankCompactF (R B w κ : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let K := (Fin.last n).castSucc.castSucc
  let δ := (Fin.last (n+1)).castSucc
  let D := Fin.last (n+2)
  allQ (impQ (isSubsetF (Fin.last n) B.castSucc)
    (impQ (baireCompactF (Fin.last n) B.castSucc w.castSucc)
      (exQ (belongsF (Fin.last (n+1)) κ.castSucc.castSucc ⊓
        (groundImageSupF R.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)) ⊓
          exQ (isSubsetF D K ⊓ (embedsF D (l w) ⊓ groundImageSupF (l R) D δ)))))))

theorem realize_groundRankCompact (R B w κ : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRankCompactF R B w κ).Realize e v ↔
      groundRankCompact (v R) (v B) (v w) (v κ) := by
  simp only [groundRankCompactF,groundRankCompact,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_isSubset,realize_embeds,
    realize_baireCompact,realize_groundImageSup,Fin.snoc_last,Fin.snoc_castSucc]

/-- The graph conditions for a rank. Regularity and uncountability of κ
are separate hypotheses or conclusions at its uses. -/
def groundRankData (R B w κ : M) : Prop :=
  functionGraph R B κ ∧ groundRankMonotone R B w ∧ groundRankCofinal R B κ ∧
    groundRankCompact R B w κ

def groundRankDataF (R B w κ : Fin n) : Code n :=
  functionGraphF R B κ ⊓ (groundRankMonotoneF R B w ⊓
    (groundRankCofinalF R B κ ⊓ groundRankCompactF R B w κ))

theorem realize_groundRankData (R B w κ : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundRankDataF R B w κ).Realize e v ↔ groundRankData (v R) (v B) (v w) (v κ) := by
  simp only [groundRankDataF,groundRankData,BoundedFormula.realize_inf,
    realize_functionGraph,realize_groundRankMonotone,realize_groundRankCofinal,realize_groundRankCompact]

variable [M ⊨ ZFC.theory] {w μ κ V F X T B P : M}

theorem ground_cover_rank (hκ : groundHartogs μ κ) (hμ : groundIndexSize μ)
    (hwm : embeds w μ) (hV : surjectiveGraph V κ F) (hw : omegaSet w)
    (hB : baireSpace B w) (ht : topology X T) (hX : lindelof X T w)
    (hP : cartesian P X B) (hcover : covers P F)
    (hop : ∀ U, belongs U F → productOpen U P X T B w)
    (hn : ∀ α, belongs α κ → ¬groundIndexedTube V α X B) :
    groundRegularCardinal κ ∧ belongs w κ ∧ ∃ R, groundRankData R B w κ := by
  obtain ⟨R,hr,hR⟩ := ground_cover_rank_exists hκ hμ hwm hV hw hB ht hX hP hcover hop
  have entries (z : M) (hz : belongs z B) (α : M) (hzα : graphAt R z α) := (hR z hz α).mp hzα
  refine ⟨hκ.regular hμ,(hκ.mem_iff hw.ordinal).mpr hwm,R,hr,?_,?_,?_⟩
  · intro x hx y hy hxy α β hxα hyβ
    exact (entries x hx α hxα).monotone hκ.cardinal.1 hw ((hB x).mp hx)
      (entries y hy β hyβ) hxy
  · exact ground_cover_rank_cofinal hκ.cardinal.1 hw hB hr entries hn
  · intro K hKB hk
    obtain ⟨δ,hδ,_⟩ := ground_image_sup hr hKB
    obtain ⟨α,hα,hbound⟩ := ground_cover_rank_compact_bound hκ hμ hwm hV hw hB ht hX
      hP hcover hop entries hk hKB
    have hδκ := hδ.bounded hκ.cardinal.1 hr hKB hα hbound
    obtain ⟨D,hDK,hDc,hDδ⟩ := ground_rank_countable_attainment hκ.cardinal.1 hw hB ht hX
      hop hV.1 hr entries hk hKB hδ hδκ
    exact ⟨δ,hδκ,hδ,D,hDK,hDc,hDδ⟩

end Michael.Internal
