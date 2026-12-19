module

public import Michael.Forcing.GroundFiniteUnions
public import Michael.Ultra.GroundUltrafilter

/-! # Ultrafilters obtained from covers with no finite subcover -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundAvoid (A K G : M) : Prop :=
  ∀ x, belongs x A ↔ belongs x K ∧ ∀ V, belongs V G → ¬belongs x V

def groundAvoidF (A K G : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) A.castSucc)
    (belongsF (Fin.last n) K.castSucc ⊓ allQ
      (impQ (belongsF (Fin.last (n+1)) G.castSucc.castSucc)
        (notQ (belongsF (Fin.last n).castSucc (Fin.last (n+1)))))))

theorem realize_groundAvoid (A K G : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundAvoidF A K G).Realize e v ↔ groundAvoid (v A) (v K) (v G) := by
  simp only [groundAvoidF,groundAvoid,allQ,iffQ,impQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_imp,
    BoundedFormula.realize_not,BoundedFormula.realize_inf,realize_belongs,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w K F : M}

theorem ground_avoid (K G : M) : ∃! A, groundAvoid A K G := by
  obtain ⟨A,hA⟩ := ground_separate K
    (allQ (impQ (belongsF 2 0) (notQ (belongsF 1 2)))) ![G]
  have ha : groundAvoid A K G := by
    intro x
    simp only [hA,allQ,impQ,notQ,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_not,realize_belongs]
    rfl
  exact ⟨A,ha,fun B hb => extensionality fun x => (hb x).trans (ha x).symm⟩

theorem ground_bad_cover_ultrafilter (hw : omegaSet w)
    (hbad : ∀ G, isSubset G F → groundFinite G w → ¬covers K G) :
    ∃ U, ultrafilterOn K U ∧ ∀ V, belongs V F →
      ∃ A, belongs A U ∧ ∀ x, belongs x A → ¬belongs x V := by
  obtain ⟨Q,hQ⟩ := ground_powerset K
  let φ : Code 4 := exQ (isSubsetF 4 1 ⊓ (groundFiniteF 4 2 ⊓ groundAvoidF 3 0 4))
  obtain ⟨B,hB⟩ := ground_separate Q φ ![K,F,w]
  have hb (A : M) : belongs A B ↔
      ∃ G, isSubset G F ∧ groundFinite G w ∧ groundAvoid A K G := by
    have h := hB A
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_isSubset,realize_groundFinite,realize_groundAvoid] at h
    change belongs A B ↔ belongs A Q ∧ ∃ G,
      isSubset G F ∧ groundFinite G w ∧ groundAvoid A K G at h
    refine h.trans ⟨And.right,?_⟩
    rintro ⟨G,hGF,hG,hA⟩
    exact ⟨(hQ A).mpr (fun x hx => ((hA x).mp hx).1),G,hGF,hG,hA⟩
  have hbase : groundFilterBasis K B := by
    refine ⟨?_,?_,?_,?_⟩
    · obtain ⟨e,_,he⟩ := hw.1.1
      obtain ⟨A,hA,_⟩ := ground_avoid K e
      exact ⟨A,(hb A).mpr ⟨e,fun x hx => (he x hx).elim,
        groundFinite.empty hw he,hA⟩⟩
    · intro A hA
      obtain ⟨_,_,_,ha⟩ := (hb A).mp hA
      exact fun x hx => ((ha x).mp hx).1
    · intro A hA
      obtain ⟨G,hGF,hG,ha⟩ := (hb A).mp hA
      by_contra hne
      apply hbad G hGF hG
      intro x hx
      by_contra hnx
      apply hne
      exact ⟨x,(ha x).mpr ⟨hx,fun V hVG hxV => hnx ⟨V,hVG,hxV⟩⟩⟩
    · intro A D hA hD
      obtain ⟨G,hGF,hG,ha⟩ := (hb A).mp hA
      obtain ⟨H,hHF,hH,hd⟩ := (hb D).mp hD
      obtain ⟨J,hJ⟩ := ground_union₂ G H
      obtain ⟨E,hE,_⟩ := ground_avoid K J
      refine ⟨E,(hb E).mpr ⟨J,?_,hG.union hw hH (fun x hx => (hJ x).mp hx),hE⟩,?_,?_⟩
      · intro V hV
        exact ((hJ V).mp hV).elim (hGF V) (hHF V)
      · intro x hx
        obtain ⟨hxK,havoid⟩ := (hE x).mp hx
        exact (ha x).mpr ⟨hxK,fun V hV => havoid V ((hJ V).mpr (.inl hV))⟩
      · intro x hx
        obtain ⟨hxK,havoid⟩ := (hE x).mp hx
        exact (hd x).mpr ⟨hxK,fun V hV => havoid V ((hJ V).mpr (.inr hV))⟩
  obtain ⟨U,hU,hBU⟩ := hbase.extend
  refine ⟨U,hU,fun V hVF => ?_⟩
  obtain ⟨G,hG⟩ := doubleton_exists V V
  have hg : singletonSet G V := by
    intro x
    exact (hG x).trans ⟨fun h => h.elim id id,fun h => .inl h⟩
  obtain ⟨A,hA,_⟩ := ground_avoid K G
  have hGF : isSubset G F := fun x hx => ((hg x).mp hx).symm ▸ hVF
  exact ⟨A,hBU A ((hb A).mpr ⟨G,hGF,groundFinite.singleton hw hg,hA⟩),
    fun x hx => ((hA x).mp hx).2 V ((hg V).mpr rfl)⟩

end Michael.Internal
