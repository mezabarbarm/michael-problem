module

public import Michael.Forcing.GroundRelativeLaverPredensityBlock

/-!
# Uniformizing the prefix decision tables in the old model

The result is an internal graph, so the prefix extension can ask for
the decision table of a condition chosen only after seeing its generic.
The graph codes all decisions of the fixed names, not just a dense part.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {t x a D F i y d T J : M} {ho : forcingOrder P R t}

structure groundWordTables (ho : forcingOrder P R t) (π S L w b B W D F J : M)
    : Prop extends groundWordNames ho π S L w b B W D F where
  tables : functionOn J D
  finite : ∀ x a T, graphAt π x a → graphAt J x T →
    groundDecisionTable R a w B T ∧ groundFiniteRows R a w B T
  exactAt : ∀ x, ∀ N : GroundName P, graphAt F x N.val →
    ∀ T, graphAt J x T → ∀ d, belongs d P → ∀ i, belongs i w → ∀ y, belongs y B →
      (atomLookup T d i y ↔ ho.decidesValue d N i y)

theorem groundWordNames.internal_tables [Countable M]
    (h : groundWordNames ho π S L w b B W D F)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L)
    (hw : omegaSet w) (hfin : groundFiniteRows L b w B W) :
    ∃ J, groundWordTables ho π S L w b B W D F J := by
  let φ : Code 9 := exQ (exQ (graphAtF 0 7 9 ⊓ (graphAtF 1 7 10 ⊓
    (groundDecisionTableF 3 9 5 6 8 ⊓ (groundFiniteRowsF 3 9 5 6 8 ⊓
    allQ (impQ (belongsF 11 2) (allQ (impQ (belongsF 12 5) (allQ (impQ (belongsF 13 6)
      (iffQ (atomLookupF 8 11 12 13) (exQ (exQ (checkedNameF 2 4 12 14 ⊓
        (checkedNameF 2 4 13 15 ⊓ groundForcedGraphF 2 3 11 10 14 15)))))))))))))))
  let u : Fin 7 → M := ![π,F,P,R,t,w,B]
  have eq (x T : M) : φ.Realize default (Fin.snoc (Fin.snoc u x) T) ↔
      ∃ a z, graphAt π x a ∧ graphAt F x z ∧
        groundDecisionTable R a w B T ∧ groundFiniteRows R a w B T ∧
          ∀ d, belongs d P → ∀ i, belongs i w → ∀ y, belongs y B →
            (atomLookup T d i y ↔ groundForcedGraph P R d z (ho.check i).val (ho.check y).val) := by
    simp only [φ,exQ,allQ,impQ,iffQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_iff,
      realize_graphAt,realize_belongs,realize_groundDecisionTable,realize_groundFiniteRows,
      realize_atomLookup,realize_checkedName,realize_groundForcedGraph]
    refine exists_congr fun a => exists_congr fun z =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun d => imp_congr_right fun _ =>
      forall_congr' fun i => imp_congr_right fun _ => forall_congr' fun y =>
      imp_congr_right fun _ => iff_congr Iff.rfl ?_
    change (∃ e f, checkedName P t i e ∧ checkedName P t y f ∧ groundForcedGraph P R d z e f) ↔ _
    constructor
    · rintro ⟨e,f,he,hf,hv⟩
      rw [he.unique (ho.checked i),hf.unique (ho.checked y)] at hv
      exact hv
    · exact fun h' => ⟨_,_,ho.checked i,ho.checked y,h'⟩
  obtain ⟨J,hJ,hJ'⟩ := ground_uniformize D φ u (by
    intro x hx
    obtain ⟨a,_,hxa,_⟩ := hπ.graph.2 x (hl.2.1 _ _ ((h.dom x).mp hx)).1
    obtain ⟨z,hz,_⟩ := h.graph.entry hx
    let N : GroundName P := ⟨z,h.name x z hz⟩
    obtain ⟨T,hT,hft,_,he⟩ := h.table (N := N) hπ hl hw hfin hxa hz
    exact ⟨T,(eq x T).mpr ⟨a,z,hxa,hz,hT,hft,he⟩⟩)
  refine ⟨J,h,hJ,?_,?_⟩
  · intro x a T hxa hxT
    obtain ⟨a',_,hxa',_,hT,hft,_⟩ := (eq x T).mp (hJ' x T hxT)
    obtain rfl := (show functionOn π S from ⟨P,hπ.graph⟩).single hxa hxa'
    exact ⟨hT,hft⟩
  · intro x N hN T hxT
    obtain ⟨_,z,_,hz,_,_,he⟩ := (eq x T).mp (hJ' x T hxT)
    obtain rfl := h.graph.single hN hz
    exact he

end Michael.Internal
