module

public import Mathlib.ModelTheory.Satisfiability
public import Michael.Forcing.GroundModelZFC

/-! Relative satisfiability bookkeeping for the uniform negative construction.
The two implications about `zfcCH` in the final statement are inputs, not axioms. -/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u

theorem michael_satisfiable_of_model {M : Type u} [Nonempty M] [language.Structure M]
    (hz : M ⊨ ZFC.theory) (hm : ¬noMichael M) :
    (insert noMichaelF.not ZFC.theory).IsSatisfiable := by
  let : M ⊨ (insert noMichaelF.not ZFC.theory) := ⟨fun φ hφ => by
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ
    · exact _root_.FirstOrder.Language.Sentence.realize_not M |>.mpr
        (fun h => hm ((realize_noMichael M).mp h))
    · exact hz.realize_of_mem _ hφ⟩
  exact Theory.Model.isSatisfiable M

theorem noMichael_satisfiable_of_countable_order {M : Type u}
    [Countable M] [language.Structure M] [M ⊨ ZFC.theory]
    {P R t : M} (ho : forcingOrder P R t) (hc : groundConclusion P R t) :
    (insert noMichaelF ZFC.theory).IsSatisfiable := by
  obtain ⟨G, hg, ht, he, hn, _⟩ := ho.exists_michael_extension hc ho.2.2.2.1
  let E := hg.Extension ho.preorder
  let : Nonempty E := ⟨hg.embed ho t⟩
  let : E ⊨ (insert noMichaelF ZFC.theory) := ⟨fun φ hφ => by
    rcases Set.mem_insert_iff.mp hφ with rfl | hφ
    · exact (realize_noMichael E).mpr hn
    · exact he.model.realize_of_mem _ hφ⟩
  exact Theory.Model.isSatisfiable E

theorem michael_relative_satisfiability (hbase : zfcCH.IsSatisfiable)
    (hpos : ∀ (M : Type) [language.Structure M] [Countable M], M ⊨ zfcCH → ¬noMichael M)
    (hneg : ∀ (M : Type) [language.Structure M] [Countable M], M ⊨ zfcCH → groundExtension M) :
    (insert noMichaelF.not ZFC.theory).IsSatisfiable ∧
      (insert noMichaelF ZFC.theory).IsSatisfiable := by
  classical
  let φ : language.Sentence := ⊥
  have ht : ¬ (∀ (M : Type) [language.Structure M] [Countable M], M ⊨ zfcCH → M ⊨ φ) := by
    intro ha
    let M := hbase.some
    have hm : M ⊨ zfcCH := inferInstance
    exact _root_.FirstOrder.Language.Sentence.not_realize_bot M
      (((zfcCH_valid_iff_countable φ).mpr ha) M hm)
  by_contra hn
  apply ht
  intro M _ _ hz
  let : M ⊨ ZFC.theory := ((model_zfcCH_iff M).mp hz).1
  have hpos' : (insert noMichaelF.not ZFC.theory).IsSatisfiable := by
    let : Nonempty M := by
      obtain ⟨w, _⟩ := ground_omega (M := M)
      exact ⟨w⟩
    exact michael_satisfiable_of_model inferInstance (hpos M hz)
  obtain ⟨P,R,t,ho,hc⟩ := hneg M hz
  exact (hn ⟨hpos', noMichael_satisfiable_of_countable_order ho hc⟩).elim

end Michael.Internal
