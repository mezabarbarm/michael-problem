module

public import Michael.Forcing.GroundRelativeLaverPredensityFits
public import Michael.Forcing.GroundRelativeLaverTaggedGuards

/-!
# One internal relation of legal choices for a fixed old row

This relation is definable in the original ground model from H. Its
tag c need not be in the hull. We make no assumption that the dense
set D or the input decision table is downward closed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {σ τ J H n K D : M}

def groundWordGuards (R L σ Z τ U w b B W J H D n K A : M) : Prop :=
  ∀ c s t, groundTaggedGuard A c s t ↔
    belongs s D ∧ belongs s U ∧ belongs t U ∧
    (∃ d, graphAt σ s d ∧ graphAt Z t d) ∧ (∃ a, graphAt τ t a ∧ graphAt R c a) ∧
    (∃ z, belongs z K ∧ groundRowBelow L b B W n s z) ∧
    ∃ T, graphAt J s T ∧ groundWordCover w B R Z T H τ t c

theorem ground_word_guards (hR : preorderOn P R) (hZ : preorderOn Q Z)
    (L σ τ U w b B W J H D n K : M) :
    ∃ A, groundWordGuards R L σ Z τ U w b B W J H D n K A := by
  obtain ⟨E,hE,_⟩ := ground_product D Q
  let φ : Code 17 := exQ (exQ (pairCodeF 16 17 18 ⊓
    (belongsF 17 5 ⊓ (belongsF 18 5 ⊓
    (exQ (graphAtF 2 17 19 ⊓ graphAtF 3 18 19) ⊓
    (exQ (graphAtF 4 18 19 ⊓ graphAtF 0 15 19) ⊓
    (exQ (belongsF 19 14 ⊓ groundRowBelowF 1 7 8 9 13 17 19) ⊓
      exQ (graphAtF 10 17 19 ⊓ groundWordCoverF 6 8 0 3 19 11 4 18 15))))))))
  let u : Fin 15 → M := ![R,L,σ,Z,τ,U,w,b,B,W,J,H,D,n,K]
  obtain ⟨A,hA⟩ := groundLocalRequest.relation P E φ u
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_pairCode,
    realize_belongs,realize_graphAt,realize_groundRowBelow,realize_groundWordCover] at hA
  have he : ∀ c z, graphAt A c z ↔ belongs c P ∧ belongs z E ∧ ∃ s t, pairCode z s t ∧
      belongs s U ∧ belongs t U ∧ (∃ d, graphAt σ s d ∧ graphAt Z t d) ∧
      (∃ a, graphAt τ t a ∧ graphAt R c a) ∧
      (∃ y, belongs y K ∧ groundRowBelow L b B W n s y) ∧
      ∃ T, graphAt J s T ∧ groundWordCover w B R Z T H τ t c := hA
  refine ⟨A,?_⟩
  intro c s t
  constructor
  · rintro ⟨z,hz,hst⟩
    obtain ⟨_,hzE,s',t',he',h⟩ := (he _ _).mp hz
    obtain ⟨rfl,rfl⟩ := hst.inj he'
    obtain ⟨y,hy,r,_,hyr⟩ := (hE z).mp hzE
    obtain ⟨rfl,rfl⟩ := hst.inj hyr
    exact ⟨hy,h⟩
  · rintro ⟨hsD,hsU,htU,⟨d,hsd,htd⟩,⟨a,hta,hca⟩,h⟩
    obtain ⟨z,hst⟩ := pairCode_exists s t
    exact ⟨z,(he c z).mpr ⟨(hR.2.1 _ _ hca).1,
      (hE z).mpr ⟨s,hsD,t,(hZ.2.1 _ _ htd).1,hst⟩,s,t,hst,hsU,htU,
      ⟨d,hsd,htd⟩,⟨a,hta,hca⟩,h⟩,hst⟩

omit [M ⊨ ZFC.theory] in
theorem groundWordGuards.sound (h : groundWordGuards R L σ Z τ U w b B W J H D n K A)
    (hR : preorderOn P R) (hZ : preorderOn Q Z) (hτ : GroundProjection τ Q Z P R)
    (hD : isSubset D S) :
    groundTaggedGuards S σ Z U A R τ ∧
      (∀ c s t, groundTaggedGuard A c s t → ∃ y, belongs y K ∧ groundRowBelow L b B W n s y) ∧
      (∀ c s t, groundTaggedGuard A c s t → ∀ d a, graphAt τ d a → graphAt Z d t →
        graphAt R a c → groundWordFits w B Z J H d s) := by
  refine ⟨?_,?_,?_⟩
  · intro c s t hg
    obtain ⟨hsD,hsU,htU,hs,ht,_⟩ := (h c s t).mp hg
    exact ⟨hD _ hsD,hsU,htU,hs,ht⟩
  · intro c s t hg
    exact ((h c s t).mp hg).2.2.2.2.2.1
  · intro c s t hg d a hda hdt hac
    obtain ⟨_,_,_,_,_,_,T,hsT,hc⟩ := (h c s t).mp hg
    exact hc.fits hτ hR hZ hsT hda hdt hac

end Michael.Internal
