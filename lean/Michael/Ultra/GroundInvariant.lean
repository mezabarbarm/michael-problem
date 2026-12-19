module

public import Michael.Ultra.GroundDirected

/-! # Finite subfamilies, countable uniformization and directed limits -/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w Ω A b F S H : M}

def groundUltraInvariant (Ω w A : M) : Prop :=
  ∀ R, isSubset R A → groundFinite R w →
    ∃ b, groundMonPlus w b ∧ groundUltraUniform Ω w R b

def groundUltraInvariantF (Ω w A : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let R := Fin.last n
  let b := Fin.last (n+1)
  allQ (impQ (isSubsetF R A.castSucc) (impQ (groundFiniteF R w.castSucc)
    (exQ (groundMonPlusF (l w) b ⊓ groundUltraUniformF (l Ω) (l w) R.castSucc b))))

theorem realize_groundUltraInvariant (Ω w A : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundUltraInvariantF Ω w A).Realize a v ↔ groundUltraInvariant (v Ω) (v w) (v A) := by
  simp only [groundUltraInvariantF,groundUltraInvariant,allQ,impQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_isSubset,realize_groundFinite,realize_groundMonPlus,realize_groundUltraUniform,
    Fin.snoc_last,Fin.snoc_castSucc]

theorem groundUltraUniform.down (h : groundUltraUniform Ω w A b) {D : M} (hd : isSubset D A) :
    groundUltraUniform Ω w D b := by
  intro R N l q G hh
  exact h R N l q G ⟨hh.1,fun r hr => hd r (hh.2.1 r hr),hh.2.2⟩

theorem groundUltraUniform.invariant (h : groundUltraUniform Ω w A b) (hb : groundMonPlus w b) :
    groundUltraInvariant Ω w A := fun _ hs _ => ⟨b,hb,h.down hs⟩

variable [M ⊨ ZFC.theory]

theorem groundUltraInvariant.empty (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (ha : isEmptySet A) : groundUltraInvariant Ω w A := by
  obtain ⟨b,hb⟩ := hw.monPlus
  exact (groundUltraUniform.initial hw hΩ ha b).invariant hb

theorem groundUltraInvariant.directed (hw : omegaSet w) (hΩ : groundUltraEntries w Ω)
    (ha : unionSet A F) (hi : ∀ B, belongs B F → groundUltraInvariant Ω w B)
    (hd : ∀ B, belongs B F → ∀ C, belongs C F → ∃ D, belongs D F ∧ isSubset B D ∧ isSubset C D) :
    groundUltraInvariant Ω w A := by
  by_cases he : ∃ B, belongs B F
  · intro R hr hf
    obtain ⟨B,hB,hs⟩ := hf.directed hw he hd (fun r h => (ha r).mp (hr r h))
    exact hi B hB R hs hf
  · exact .empty hw hΩ (fun x hx => by
      obtain ⟨B,hB,_⟩ := (ha x).mp hx
      exact he ⟨B,hB⟩)

theorem groundUltraInvariant.uniform (h : groundUltraInvariant Ω w A) (hw : omegaSet w)
    (hΩ : groundUltraEntries w Ω) (ha : embeds A w) :
    ∃ b, groundMonPlus w b ∧ groundUltraUniform Ω w A b := by
  obtain ⟨D,hd,_⟩ := ground_finite_subsets A w
  let φ : Code 4 := groundMonPlusF 1 3 ⊓ groundUltraUniformF 0 1 2 3
  have hv (R b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![Ω,w] R) b) ↔
      groundMonPlus w b ∧ groundUltraUniform Ω w R b := by
    simp only [φ,BoundedFormula.realize_inf,realize_groundMonPlus,realize_groundUltraUniform]
    rfl
  obtain ⟨u,hu,he⟩ := ground_uniformize D φ ![Ω,w] (by
    intro R hr
    simp only [hv]
    exact h R ((hd R).mp hr).1 ((hd R).mp hr).2)
  simp only [hv] at he
  obtain ⟨Y,hy,_⟩ := hu.range
  obtain ⟨x,hx,h⟩ := ground_countable_baire_bound hw
    ((hu.onto hy).reverse.trans (hd.countable hw ha)) (by
      intro y hy'
      obtain ⟨R,hr⟩ := (hy y).mp hy'
      exact (he R y hr).1.1)
  obtain ⟨b,hb,hle⟩ := ground_monotone_envelope hw hx
  refine ⟨b,hb,fun R N l q G hD => ?_⟩
  obtain ⟨y,hry,_⟩ := hu.entry ((hd R).mpr ⟨hD.2.1,hD.1⟩)
  obtain ⟨hY,hs⟩ := he R y hry
  have hstar := groundEventuallyLE.trans hw hx (h y ((hy y).mpr ⟨R,hry⟩)) (hle.eventually hw)
  exact hs.mono hw hΩ hY.1 hstar R N l q G ⟨hD.1,fun _ => id,hD.2.2⟩

theorem groundUltraInvariant.add_selector (h : groundUltraInvariant Ω w A) (hw : omegaSet w)
    (hΩ : groundUltraEntries w Ω) (ha : embeds A w) (hs : groundSinglePick S) :
    ∃ B f r, (∀ x, belongs x B ↔ belongs x A ∨ x = r) ∧ groundMonPlus w f ∧
      pairCode r S f ∧ embeds B w ∧ groundUltraInvariant Ω w B := by
  obtain ⟨b,hb,hu⟩ := h.uniform hw hΩ ha
  obtain ⟨f,r,hf,_,hr,hadd⟩ := hu.selector hw hΩ hb.1 hs
  obtain ⟨D,hd⟩ := doubleton_exists r r
  obtain ⟨B,hB⟩ := ground_union₂ A D
  have h' (x : M) := (hB x).trans (or_congr Iff.rfl (singleton_iff.mpr hd x))
  exact ⟨B,f,r,h',hf,hr,hw.indexSize.adjoin ha (fun _ => (h' _).mp),
    (hadd.adjoin h').invariant hf⟩

end Michael.Internal
