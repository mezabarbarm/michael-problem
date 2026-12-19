module

public import Michael.Forcing.GroundTreeCompact

/-! # Compact Baire subspaces have internally finite coordinate ranges -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundDigitOpen (D B i a : M) : Prop :=
  ∀ g, belongs g D ↔ belongs g B ∧ graphAt g i a

def groundDigitOpenF (D B i a : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (belongsF (Fin.last n) B.castSucc ⊓ graphAtF (Fin.last n) i.castSucc a.castSucc))

theorem realize_groundDigitOpen (D B i a : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundDigitOpenF D B i a).Realize e v ↔ groundDigitOpen (v D) (v B) (v i) (v a) := by
  simp only [groundDigitOpenF,groundDigitOpen,allQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_inf,
    realize_belongs,realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {K B w D i a : M}

theorem ground_digit_open (B i a : M) : ∃! D, groundDigitOpen D B i a := by
  obtain ⟨D,hD⟩ := ground_separate B (graphAtF 2 0 1) ![i,a]
  have hd : groundDigitOpen D B i a := by
    intro g
    simp only [hD,realize_graphAt]
    rfl
  exact ⟨D,hd,fun E he => extensionality fun g => (he g).trans (hd g).symm⟩

theorem groundDigitOpen.open (h : groundDigitOpen D B i a) (hw : omegaSet w)
    (hi : belongs i w) : baireOpen D B w := by
  obtain ⟨m,hm,hstep⟩ := hw.1.2 i hi
  have him : belongs i m := (hstep i).mpr (.inr rfl)
  refine ⟨fun g hg => ((h g).mp hg).1,fun g hg => ⟨m,hm,fun f hf hgf => ?_⟩⟩
  exact (h f).mpr ⟨hf,(hgf i him a).mp ((h g).mp hg).2⟩

theorem baireCompact.coordinateFinite (hk : baireCompact K B w)
    (hw : omegaSet w) (hB : baireSpace B w) (hKB : isSubset K B) :
    groundCoordinateFinite K w := by
  intro i hi
  obtain ⟨L,G,hG,hG'⟩ := ground_function w (groundDigitOpenF 3 0 1 2) ![B,i] (by
    intro a _
    simp only [realize_groundDigitOpen]
    exact ground_digit_open B i a)
  have hg (a D : M) (ha : belongs a w) (haD : graphAt G a D) : groundDigitOpen D B i a :=
    (realize_groundDigitOpen _ _ _ _ _ _).mp ((hG' a ha D).mp haD)
  have hopen (D : M) (hD : belongs D L) : baireOpen D B w := by
    obtain ⟨a,ha,haD⟩ := hG.2 D hD
    exact (hg a D ha haD).open hw hi
  have hcover : covers K L := by
    intro g hgK
    have hgB := hKB g hgK
    obtain ⟨a,ha,hia,_⟩ := ((hB g).mp hgB).2 i hi
    obtain ⟨D,hDL,haD,_⟩ := hG.1.2 a ha
    exact ⟨D,hDL,(hg a D ha haD g).mpr ⟨hgB,hia⟩⟩
  obtain ⟨E,hEL,hEf,hcoverE⟩ := hk L hopen hcover
  let φ : Code 4 := belongsF 3 0 ⊓ graphAtF 1 3 2
  obtain ⟨H,hH,hH'⟩ := ground_uniformize E φ ![w,G] (by
    intro D hD
    obtain ⟨a,ha,haD⟩ := hG.2 D (hEL D hD)
    refine ⟨a,?_⟩
    simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    exact ⟨ha,haD⟩)
  have hh (D a : M) (hDa : graphAt H D a) : belongs a w ∧ graphAt G a D := by
    have h := hH' D a hDa
    simp only [φ,BoundedFormula.realize_inf,realize_belongs,realize_graphAt] at h
    exact h
  obtain ⟨A,hA,_⟩ := hH.range
  refine ⟨A,(show groundFinite E w from hEf).image (hH.onto hA),?_⟩
  intro g hgK a hga
  obtain ⟨D,hDE,hgD⟩ := hcoverE g hgK
  obtain ⟨b,hDb,_⟩ := hH.entry hDE
  obtain ⟨hb,hbD⟩ := hh D b hDb
  have hgb := ((hg b D hb hbD g).mp hgD).2
  obtain rfl := ((hB g).mp (hKB g hgK)).single hi hgb hga
  exact (hA _).mpr ⟨D,hDb⟩

end Michael.Internal
