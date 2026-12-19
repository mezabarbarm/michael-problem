module

public import Michael.Forcing.GroundRelativeLaverPredensityDescending

/-!
# Interpretations of arbitrary decision tables in a model of ZFC

An interpretation is one word with a single witness below the starting
condition for each finite initial segment. The decision table need not
be open, so each witness extends one actual decision per earlier row.
We keep the latter decisions below the starting condition as well.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {x i v y : M}

def groundRowWord (w L b B W x v : M) : Prop :=
  functionGraph v w B ∧ ∀ k, belongs k w → ∃ r, graphAt L r x ∧
    ∀ i y, belongs i k → graphAt v i y →
      ∃ t, graphAt L t x ∧ graphAt L r t ∧ groundDecision L b B W i t y

def groundRowWordF {k : ℕ} (w L b B W x v : Fin k) : Code k :=
  groundReindex (functionGraphF 6 0 3 ⊓ allQ (impQ (belongsF 7 0) (exQ
    (graphAtF 1 8 5 ⊓ allQ (allQ (impQ (belongsF 9 7) (impQ (graphAtF 6 9 10)
      (exQ (graphAtF 1 11 5 ⊓ (graphAtF 1 8 11 ⊓ groundDecisionF 1 2 3 4 9 11 10))))))))))
    ![w,L,b,B,W,x,v]

theorem realize_groundRowWord {k : ℕ} (w L b B W x v : Fin k) (a : Empty → M) (u : Fin k → M) :
    (groundRowWordF w L b B W x v).Realize a u ↔
      groundRowWord (u w) (u L) (u b) (u B) (u W) (u x) (u v) := by
  simp only [groundRowWordF,groundRowWord,realize_groundReindex,allQ,impQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs,realize_graphAt,realize_groundDecision,
    realize_functionGraph]
  rfl

theorem groundDecisionTable.word (ht : groundDecisionTable L b w B W)
    (hw : omegaSet w) (hl : preorderOn S L) (hx : graphAt L x b) :
    ∃ v, groundRowWord w L b B W x v := by
  obtain ⟨F,hF,hchain⟩ := ht.descending hw hl hx
  obtain ⟨v,hv,he⟩ := ground_uniformize w
    (exQ (graphAtF 0 5 7 ⊓ groundDecisionF 1 2 3 4 5 7 6)) ![F,L,b,B,W] (by
      intro i hi
      obtain ⟨r,hr,_⟩ := hF.entry hi
      obtain ⟨y,hy⟩ := (hchain i r hr).2.1
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
        realize_groundDecision]
      exact ⟨y,r,hr,hy⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_groundDecision] at he
  have e : ∀ i y, graphAt v i y → ∃ r, graphAt F i r ∧ groundDecision L b B W i r y := he
  refine ⟨v,hv.bounded_by (by
    intro i y hiy
    obtain ⟨r,_,hr⟩ := e i y hiy
    exact hr.2.1),?_⟩
  intro k hk
  obtain ⟨s,hs,_⟩ := hF.entry hk
  refine ⟨s,(hchain _ _ hs).1,?_⟩
  intro i y hi hiy
  obtain ⟨r,hr,hry⟩ := e i y hiy
  exact ⟨r,(hchain _ _ hr).1,(hchain _ _ hs).2.2 i r hi hr,hry⟩

omit [M ⊨ ZFC.theory] in
theorem groundRowWord.letter (h : groundRowWord w L b B W x v)
    (hw : omegaSet w) (hi : belongs i w) (hy : graphAt v i y) :
    ∃ t, graphAt L t x ∧ groundDecision L b B W i t y := by
  obtain ⟨k,hk,hik⟩ := hw.1.2 _ hi
  obtain ⟨_,_,hr⟩ := h.2 k hk
  obtain ⟨t,ht,_,hd⟩ := hr i y ((hik i).mpr (.inr rfl)) hy
  exact ⟨t,ht,hd⟩

end Michael.Internal
