module

public import Michael.Forcing.GroundTopologyFinite
public import Michael.Forcing.BaireTopology

/-! # Baire neighborhoods in an arbitrary ground structure -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def baireOpenF (U B w : Fin n) : Code n :=
  isSubsetF U B ⊓ allQ (impQ (belongsF (Fin.last n) U.castSucc)
    (exQ (belongsF (Fin.last (n+1)) w.castSucc.castSucc ⊓ allQ
      (impQ (belongsF (Fin.last (n+2)) B.castSucc.castSucc.castSucc)
        (impQ (samePrefixF (Fin.last n).castSucc.castSucc (Fin.last (n+2))
          (Fin.last (n+1)).castSucc)
          (belongsF (Fin.last (n+2)) U.castSucc.castSucc.castSucc))))))

theorem realize_baireOpen (U B w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (baireOpenF U B w).Realize e v ↔ baireOpen (v U) (v B) (v w) := by
  simp only [baireOpenF,baireOpen,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_isSubset,realize_belongs,realize_samePrefix,Fin.snoc_last,Fin.snoc_castSucc]

def baireCompactF (K B w : Fin n) : Code n :=
  allQ (impQ (allQ (impQ (belongsF (Fin.last (n+1)) (Fin.last n).castSucc)
    (baireOpenF (Fin.last (n+1)) B.castSucc.castSucc w.castSucc.castSucc)) ⊓
      coversF K.castSucc (Fin.last n))
    (exQ (isSubsetF (Fin.last (n+1)) (Fin.last n).castSucc ⊓
      (finiteSetF (Fin.last (n+1)) w.castSucc.castSucc ⊓
        coversF K.castSucc.castSucc (Fin.last (n+1))))))

theorem realize_baireCompact (K B w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (baireCompactF K B w).Realize e v ↔ baireCompact (v K) (v B) (v w) := by
  simp only [baireCompactF,baireCompact,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_isSubset,realize_belongs,realize_baireOpen,realize_covers,realize_finiteSet,
    Fin.snoc_last,Fin.snoc_castSucc,and_imp]

def groundCylinder (U B f m : M) : Prop :=
  ∀ g, belongs g U ↔ belongs g B ∧ samePrefix f g m

def groundCylinderF (U B f m : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) U.castSucc)
    (belongsF (Fin.last n) B.castSucc ⊓ samePrefixF f.castSucc (Fin.last n) m.castSucc))

theorem realize_groundCylinder (U B f m : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundCylinderF U B f m).Realize e v ↔ groundCylinder (v U) (v B) (v f) (v m) := by
  simp only [groundCylinderF,groundCylinder,allQ,iffQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_belongs,
    realize_samePrefix,Fin.snoc_last,Fin.snoc_castSucc]

theorem samePrefix.refl (f m : M) : samePrefix f f m := fun _ _ _ => Iff.rfl

theorem samePrefix.symm {f g m : M} (h : samePrefix f g m) : samePrefix g f m :=
  fun x hx y => (h x hx y).symm

theorem samePrefix.trans {f g h m : M} (h₁ : samePrefix f g m) (h₂ : samePrefix g h m) :
    samePrefix f h m := fun x hx y => (h₁ x hx y).trans (h₂ x hx y)

theorem groundFinite_iff_finiteSet (A w : M) : groundFinite A w ↔ finiteSet A w := Iff.rfl

variable [M ⊨ ZFC.theory] {A B D f w U m : M}

theorem ground_cylinder (B f m : M) : ∃! U, groundCylinder U B f m := by
  obtain ⟨U,hU⟩ := ground_separate B (samePrefixF 0 2 1) ![f,m]
  have hu : groundCylinder U B f m := by
    intro g
    simp only [hU,realize_samePrefix]
    rfl
  exact ⟨U,hu,fun V hv => extensionality fun g => (hv g).trans (hu g).symm⟩

omit [M ⊨ ZFC.theory] in
theorem groundCylinder.open (h : groundCylinder U B f m) (hm : belongs m w) :
    baireOpen U B w := by
  refine ⟨fun g hg => ((h g).mp hg).1,fun g hg => ?_⟩
  have hfg := ((h g).mp hg).2
  exact ⟨m,hm,fun q hq hgq => (h q).mpr ⟨hq,hfg.trans hgq⟩⟩

theorem groundFinite.countable (hw : omegaSet w) (ha : groundFinite A w) : embeds A w := by
  obtain ⟨i,hi,h⟩ := ha
  exact h.weaken (hw.transitive i hi)

theorem groundFinite.image (ha : groundFinite A w) (hf : surjectiveGraph f A D) :
    groundFinite D w := by
  obtain ⟨i,hi,h⟩ := ha
  exact ⟨i,hi,hf.reverse.trans h⟩

end Michael.Internal
