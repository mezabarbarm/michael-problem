module

public import Michael.Model.GroundSumTag
public import Michael.Model.GroundMichaelAssemblyGeneric

/-! # Internal certificates for the tag of a coordinate

A witness includes the actual table entry and its reader. All quantifiers
over stage data are ground quantifiers, so separation can be used to define
a dense set. No external choice of a sequence of readers is presupposed.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]

def groundTagBody (P R b Q V m K Y i g x j : M) : Prop :=
  ∃ J B U v d z a, groundChildren J Q ∧ injectiveGraph i J K ∧ groundRegularCarrier P R B ∧
    groundRegularMembers P R Q J B U ∧ belongs v U ∧ groundRegularRealizes P R Q v m ∧
    groundRegularReader U K i v Y d ∧ groundRegularTable P R Q V d Y g ∧
    groundRegularDecodes P R Q d x z ∧ checkedName P b j a ∧
    groundForces P R groundTagPairF b ![Q,a,z]

def groundTagBodyF : Code 12 :=
  exQ (exQ (exQ (exQ (exQ (exQ (exQ (groundChildrenF 12 3 ⊓
      (injectiveGraphF 8 12 6 ⊓
      (groundRegularCarrierF 0 1 13 ⊓
      (groundRegularMembersF 0 1 3 12 13 14 ⊓
      (belongsF 15 14 ⊓
      (groundRegularRealizesF 0 1 3 15 5 ⊓
      (groundRegularReaderF 14 6 8 15 7 16 ⊓
      (groundRegularTableF 0 1 3 4 16 7 9 ⊓
      (groundRegularDecodesF 0 1 3 16 10 17 ⊓
      (checkedNameF 0 2 11 18 ⊓
      (groundForcesF groundTagPairF 0 1 2 ![3,18,17])))))))))))))))))

private theorem tag_comp3 {n : ℕ} (v : Fin n → M) (a b c : Fin n) :
    v ∘ ![a,b,c] = ![v a,v b,v c] := by
  funext i; fin_cases i <;> rfl

theorem realize_groundTagBody (v : Fin 12 → M) :
    groundTagBodyF.Realize default v ↔
      groundTagBody (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)
        (v 10) (v 11) := by
  simp only [groundTagBodyF,groundTagBody,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundChildren,realize_injectiveGraph,
    realize_groundRegularCarrier,realize_groundRegularMembers,realize_belongs,
    realize_groundRegularRealizes,realize_groundRegularReader,realize_groundRegularTable,
    realize_groundRegularDecodes,realize_checkedName,realize_groundForces,tag_comp3]
  rfl

def groundTagRecord (T C w K j δ s : M) : Prop :=
  ∃ P R b Q V m Y i g S x,
    groundHistories P δ C w ∧ groundHistoryOrder R P T δ ∧ groundBlank b δ ∧
    forcingOrder P R b ∧ graphAt C δ Y ∧ graphAt T δ g ∧ groundRestriction S T δ ∧
    groundIterandSpec groundSumStepF ![K] δ S P R b Q V m ∧ graphAt s δ x ∧
    groundRegularOrder P R Q V m ∧ groundTagBody P R b Q V m K Y i g x j

def groundTagRecordF : Code 7 :=
  exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (exQ (groundHistoriesF 7 5 1 2 ⊓
      (groundHistoryOrderF 8 7 0 5 ⊓
      (groundBlankF 9 5 ⊓
      (forcingOrderF 7 8 9 ⊓
      (graphAtF 1 5 13 ⊓
      (graphAtF 0 5 15 ⊓
      (groundRestrictionF 16 0 5 ⊓
      (groundIterandSpecF groundSumStepF ![3] 5 16 7 8 9 10 11 12 ⊓
      (graphAtF 6 5 17 ⊓
      (groundRegularOrderF 7 8 10 11 12 ⊓
      (groundReindex groundTagBodyF ![7,8,9,10,11,12,3,13,14,15,17,4])))))))))))))))))))))

private theorem tag_comp1 {n : ℕ} (v : Fin n → M) (a : Fin n) :
    v ∘ ![a] = ![v a] := by
  funext i; fin_cases i; rfl

theorem realize_groundTagRecord (v : Fin 7 → M) :
    groundTagRecordF.Realize default v ↔
      groundTagRecord (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  simp only [groundTagRecordF,groundTagRecord,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundHistories,realize_groundHistoryOrder,
    realize_groundBlank,realize_forcingOrder,realize_graphAt,realize_groundRestriction,
    realize_groundIterandSpec,realize_groundRegularOrder,realize_groundReindex,
    realize_groundTagBody,tag_comp1]
  rfl

def groundTagCutF : Code 9 :=
  exQ (belongsF 9 5 ⊓ (belongsF 6 9 ⊓
    (groundCountableBoundsF 2 9 ⊓ (groundClosedFunctionF 7 9 ⊓
      groundReindex groundTagRecordF ![0,1,2,3,4,9,8]))))

theorem realize_groundTagCut (T C w K j κ α f s : M) :
    groundTagCutF.Realize default (Fin.snoc ![T,C,w,K,j,κ,α,f] s) ↔
      ∃ δ, belongs δ κ ∧ belongs α δ ∧ groundCountableBounds w δ ∧
        groundClosedFunction f δ ∧ groundTagRecord T C w K j δ s := by
  simp only [groundTagCutF,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_groundCountableBounds,realize_groundClosedFunction,
    realize_groundReindex,realize_groundTagRecord]
  rfl

end Michael.Internal
