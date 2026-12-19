module

public import Michael.Forcing.GroundCompactIncreasing

/-! # Compact subspaces of Baire space are closed in an arbitrary ground model -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundPrefixOutside (D B f m : M) : Prop :=
  ∀ g, belongs g D ↔ belongs g B ∧ ¬samePrefix f g m

def groundPrefixOutsideF (D B f m : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) D.castSucc)
    (belongsF (Fin.last n) B.castSucc ⊓
      notQ (samePrefixF f.castSucc (Fin.last n) m.castSucc)))

theorem realize_groundPrefixOutside (D B f m : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundPrefixOutsideF D B f m).Realize e v ↔
      groundPrefixOutside (v D) (v B) (v f) (v m) := by
  simp only [groundPrefixOutsideF,groundPrefixOutside,allQ,iffQ,notQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_inf,
    BoundedFormula.realize_not,realize_belongs,realize_samePrefix,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {K B w f g D m : M}

theorem ground_prefix_outside (B f m : M) : ∃! D, groundPrefixOutside D B f m := by
  obtain ⟨D,hD⟩ := ground_separate B (notQ (samePrefixF 0 2 1)) ![f,m]
  have hd : groundPrefixOutside D B f m := by
    intro g
    simp only [hD,notQ,BoundedFormula.realize_not,realize_samePrefix]
    rfl
  exact ⟨D,hd,fun E he => extensionality fun g => (he g).trans (hd g).symm⟩

omit [M ⊨ ZFC.theory] in
theorem groundPrefixOutside.open (h : groundPrefixOutside D B f m) (hm : belongs m w) :
    baireOpen D B w := by
  refine ⟨fun g hg => ((h g).mp hg).1,fun g hg => ⟨m,hm,fun q hq hgq => ?_⟩⟩
  exact (h q).mpr ⟨hq,fun hfq => ((h g).mp hg).2 (hfq.trans hgq.symm)⟩

theorem samePrefix.ext (hw : omegaSet w) (hf : functionGraph f w w)
    (hg : functionGraph g w w) (h : ∀ m, belongs m w → samePrefix f g m) : f = g := by
  apply functionOn.ext (show functionOn f w from ⟨w,hf⟩) ⟨w,hg⟩
  intro i hi a
  obtain ⟨m,hm,hs⟩ := hw.1.2 i hi
  exact h m hm i ((hs i).mpr (.inr rfl)) a

theorem baireCompact.closed (hk : baireCompact K B w) (hw : omegaSet w)
    (hB : baireSpace B w) (hKB : isSubset K B) : groundPrefixClosed K B w := by
  intro f hf happrox
  by_contra hnot
  obtain ⟨L,H,hH,hH'⟩ := ground_function w (groundPrefixOutsideF 3 0 1 2) ![B,f] (by
    intro m _
    simp only [realize_groundPrefixOutside]
    exact ground_prefix_outside B f m)
  have hh (i D : M) (hi : belongs i w) (hiD : graphAt H i D) : groundPrefixOutside D B f i :=
    (realize_groundPrefixOutside _ _ _ _ _ _).mp ((hH' i hi D).mp hiD)
  have hHon : functionOn H w := ⟨L,hH.1⟩
  have hL : groundRange H L := by
    intro D
    exact ⟨fun hD => by obtain ⟨i,_,hiD⟩ := hH.2 D hD; exact ⟨i,hiD⟩,
      fun ⟨i,hiD⟩ => hH.1.value (hHon.domain hiD) hiD⟩
  have hopen (i : M) (hi : belongs i w) (D : M) (hiD : graphAt H i D) :
      baireOpen D B w := (hh i D hi hiD).open hi
  have hmono (i j : M) (hi : belongs i w) (hj : belongs j w) (hij : belongs i j)
      (D E : M) (hiD : graphAt H i D) (hjE : graphAt H j E) : isSubset D E := by
    intro g hg
    obtain ⟨hgB,hn⟩ := (hh i D hi hiD g).mp hg
    exact (hh j E hj hjE g).mpr ⟨hgB,fun hp =>
      hn (hp.restrict (fun k hk => (hw.member_ordinal hj).1 i hij k hk))⟩
  have hcov : covers K L := by
    intro g hg
    by_contra hn
    have hpre : ∀ m, belongs m w → samePrefix f g m := by
      intro m hm
      by_contra hfg
      obtain ⟨D,hDL,hmD,_⟩ := hH.1.2 m hm
      exact hn ⟨D,hDL,(hh m D hm hmD g).mpr ⟨hKB g hg,hfg⟩⟩
    have he := samePrefix.ext hw ((hB f).mp hf) ((hB g).mp (hKB g hg)) hpre
    exact hnot (he.symm ▸ hg)
  obtain ⟨i,hi,D,hiD,hKD⟩ := hk.increasing_cover hw hHon hL hopen hmono hcov
  obtain ⟨g,hg,hfg⟩ := happrox i hi
  exact ((hh i D hi hiD g).mp (hKD g hg)).2 hfg

theorem baireCompact_iff_closed_finite_coordinates (hw : omegaSet w)
    (hB : baireSpace B w) (hKB : isSubset K B) :
    baireCompact K B w ↔ groundPrefixClosed K B w ∧ groundCoordinateFinite K w :=
  ⟨fun hk => ⟨hk.closed hw hB hKB,hk.coordinateFinite hw hB hKB⟩,
    fun h => h.1.compact hw hB hKB h.2⟩

end Michael.Internal
