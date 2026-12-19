module

public import Michael.Forcing.GroundFilterFinite

/-! # Internal ultrafilter convergence implies Baire compactness -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundFilterLimit (U w f : M) : Prop :=
  ∀ m, belongs m w → ∃ A, belongs A U ∧ ∀ g, belongs g A → samePrefix f g m

def groundFilterLimitF (U w f : Fin n) : Code n :=
  allQ (impQ (belongsF (Fin.last n) w.castSucc)
    (exQ (belongsF (Fin.last (n+1)) U.castSucc.castSucc ⊓ allQ
      (impQ (belongsF (Fin.last (n+2)) (Fin.last (n+1)).castSucc)
        (samePrefixF f.castSucc.castSucc.castSucc (Fin.last (n+2))
          (Fin.last n).castSucc.castSucc)))))

theorem realize_groundFilterLimit (U w f : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundFilterLimitF U w f).Realize e v ↔ groundFilterLimit (v U) (v w) (v f) := by
  simp only [groundFilterLimitF,groundFilterLimit,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_samePrefix,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w K B : M}

theorem ground_baire_compact_of_ultrafilters (hw : omegaSet w) (hKB : isSubset K B)
    (hlim : ∀ U, ultrafilterOn K U → ∃ f, belongs f K ∧ groundFilterLimit U w f) :
    baireCompact K B w := by
  intro F hop hcov
  by_contra hn
  have hbad (G : M) (hGF : isSubset G F) (hG : groundFinite G w) : ¬covers K G :=
    fun hc => hn ⟨G,hGF,hG,hc⟩
  obtain ⟨U,hU,havoid⟩ := ground_bad_cover_ultrafilter hw hbad
  obtain ⟨f,hf,hlimit⟩ := hlim U hU
  obtain ⟨V,hVF,hfV⟩ := hcov f hf
  obtain ⟨m,hm,hmV⟩ := (hop V hVF).2 f hfV
  obtain ⟨A,hAU,hA⟩ := hlimit m hm
  obtain ⟨D,hDU,hD⟩ := havoid V hVF
  obtain ⟨W,hWU,hW⟩ := hU.intersection A D hAU hDU
  obtain ⟨g,hg⟩ := hU.nonempty hWU
  obtain ⟨hgA,hgD⟩ := (hW g).mp hg
  exact hD g hgD (hmV g (hKB g (hU.typed A hAU g hgA)) (hA g hgA))

end Michael.Internal
