module

public import Michael.Forcing.GroundStageFamilies

/-! # Internal families of values and their real functions -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundReadFamily (X H Y E : M) : Prop :=
  ∀ Z, belongs Z E ↔ ∃ V, belongs V Y ∧ groundReadBits X H V Z

def groundReadFamilyF (X H Y E : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc
  allQ (iffQ (belongsF (Fin.last n) E.castSucc)
    (exQ (belongsF (Fin.last (n+1)) (l Y) ⊓
      groundReadBitsF (l X) (l H) (Fin.last (n+1)) (Fin.last n).castSucc)))

theorem realize_groundReadFamily (X H Y E : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundReadFamilyF X H Y E).Realize e v ↔ groundReadFamily (v X) (v H) (v Y) (v E) := by
  simp only [groundReadFamilyF,groundReadFamily,allQ,iffQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_groundReadBits,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundReadReals (X H Y w E : M) : Prop :=
  ∀ f, belongs f E ↔ functionGraph f w w ∧ ∃ V, belongs V Y ∧ groundReadBits X H V f

def groundReadRealsF (X H Y w E : Fin n) : Code n :=
  let l := fun i : Fin n => i.castSucc.castSucc
  allQ (iffQ (belongsF (Fin.last n) E.castSucc)
    (functionGraphF (Fin.last n) w.castSucc w.castSucc ⊓
      exQ (belongsF (Fin.last (n+1)) (l Y) ⊓
        groundReadBitsF (l X) (l H) (Fin.last (n+1)) (Fin.last n).castSucc)))

theorem realize_groundReadReals (X H Y w E : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundReadRealsF X H Y w E).Realize e v ↔
      groundReadReals (v X) (v H) (v Y) (v w) (v E) := by
  simp only [groundReadRealsF,groundReadReals,allQ,iffQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_groundReadBits,realize_functionGraph,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {X H Y E E' w Z V : M}

theorem groundReadBits.unique (h : groundReadBits X H V E)
    (h' : groundReadBits X H V E') : E = E' :=
  extensionality (fun i => (h i).trans (h' i).symm)

theorem groundReadFamily.unique (h : groundReadFamily X H Y E)
    (h' : groundReadFamily X H Y E') : E = E' :=
  extensionality (fun i => (h i).trans (h' i).symm)

theorem groundReadReals.unique (h : groundReadReals X H Y w E)
    (h' : groundReadReals X H Y w E') : E = E' :=
  extensionality (fun i => (h i).trans (h' i).symm)

theorem ground_read_family (X H Y : M) :
    ∃ E, groundReadFamily X H Y E ∧ embeds E Y := by
  obtain ⟨E,F,hF,he⟩ := ground_function Y (groundReadBitsF 0 1 2 3) ![X,H] (by
    intro V _
    simp only [realize_groundReadBits]
    exact ground_read_bits X H V)
  simp only [realize_groundReadBits] at he
  refine ⟨E,fun Z => ⟨?_,?_⟩,hF.reverse⟩
  · intro hZ
    obtain ⟨V,hV,hVZ⟩ := hF.2 Z hZ
    exact ⟨V,hV,(he V hV Z).mp hVZ⟩
  · rintro ⟨V,hV,hr⟩
    exact hF.1.value hV ((he V hV Z).mpr hr)

theorem ground_read_reals (X H Y w : M) :
    ∃ E, groundReadReals X H Y w E ∧ embeds E Y := by
  obtain ⟨A,hA,hAY⟩ := ground_read_family X H Y
  obtain ⟨E,hE⟩ := ground_separate A (functionGraphF 1 0 0) ![w]
  have he (f : M) : belongs f E ↔ belongs f A ∧ functionGraph f w w := by
    simp only [hE,realize_functionGraph]
    rfl
  refine ⟨E,?_,hAY.of_subset (fun f hf => ((he f).mp hf).1)⟩
  intro f
  exact (he f).trans ((and_congr_left (fun _ => hA f)).trans and_comm)

theorem groundReadReals.embeds (h : groundReadReals X H Y w E) : embeds E Y := by
  obtain ⟨E',hE',hi⟩ := ground_read_reals X H Y w
  exact (h.unique hE').symm ▸ hi

theorem groundReadReals.existsUnique (X H Y w : M) : ∃! E, groundReadReals X H Y w E := by
  obtain ⟨E,hE,_⟩ := ground_read_reals X H Y w
  exact ⟨E,hE,fun _ h => h.unique hE⟩

end Michael.Internal
