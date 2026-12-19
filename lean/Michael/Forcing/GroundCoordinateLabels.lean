module

public import Michael.Forcing.GroundRegularLabels
public import Michael.Forcing.GroundRegularIteration
public import Michael.Forcing.GroundCountableCodes
public import Michael.Forcing.GroundMasterCapture

/-!
# Coordinate decisions in the complete history order

The local tables of labels are chosen simultaneously by internal
uniformization. Their decisions lift to dense tests in the full order.
A prefix deciding the same label for two letters can substitute one
for the other on the right of any comparison.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {P R T C w B K κ I i L Z t Y Q S b F p d k : M}

def groundRegularComparisons (P R Y t : M) : Prop :=
  ∀ x, belongs x Y → ∀ y, belongs y Y → ∃ A, groundRegular P R A ∧
    ∀ a, belongs a P → (belongs a A ↔ atomLookup t a x y)

def groundRegularComparisonsF (P R Y t : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let x := (Fin.last n).castSucc.castSucc.castSucc
  let y := (Fin.last (n+1)).castSucc.castSucc
  let A := Fin.last (n+2)
  let a := Fin.last (n+3)
  allQ (impQ (belongsF (Fin.last n) Y.castSucc)
    (allQ (impQ (belongsF (Fin.last (n+1)) Y.castSucc.castSucc)
      (exQ (groundRegularF (l P) (l R) A ⊓ allQ (impQ (belongsF a (l P).castSucc)
        (iffQ (belongsF a A.castSucc) (atomLookupF (l t).castSucc a x y))))))))

theorem realize_groundRegularComparisons (P R Y t : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundRegularComparisonsF P R Y t).Realize a v ↔
      groundRegularComparisons (v P) (v R) (v Y) (v t) := by
  simp only [groundRegularComparisonsF,groundRegularComparisons,allQ,exQ,impQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,realize_groundRegular,
    realize_belongs,realize_atomLookup,Fin.snoc_castSucc,Fin.snoc_last]

def groundLabelLayer (T C K w i Z : M) : Prop :=
  ∃ Q S Y t, groundHistories Q i C w ∧ groundHistoryOrder S Q T i ∧
    graphAt C i Y ∧ graphAt T i t ∧ groundRegularLabels Q S K Y Z t ∧
    groundRegularComparisons Q S Y t

def groundLabelLayerF (T C K w i Z : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc
  let Q := (Fin.last n).castSucc.castSucc.castSucc
  let S := (Fin.last (n+1)).castSucc.castSucc
  let Y := (Fin.last (n+2)).castSucc
  let t := Fin.last (n+3)
  exQ (exQ (exQ (exQ (groundHistoriesF Q (l i) (l C) (l w) ⊓
    (groundHistoryOrderF S Q (l T) (l i) ⊓ (graphAtF (l C) (l i) Y ⊓
      (graphAtF (l T) (l i) t ⊓ (groundRegularLabelsF Q S (l K) Y (l Z) t ⊓
        groundRegularComparisonsF Q S Y t))))))))

theorem realize_groundLabelLayer (T C K w i Z : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLabelLayerF T C K w i Z).Realize a v ↔
      groundLabelLayer (v T) (v C) (v K) (v w) (v i) (v Z) := by
  simp only [groundLabelLayerF,groundLabelLayer,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_groundHistories,realize_groundHistoryOrder,
    realize_graphAt,realize_groundRegularLabels,realize_groundRegularComparisons,
    Fin.snoc_castSucc,Fin.snoc_last]

def groundLabeled (T C K w κ L : M) : Prop :=
  functionOn L κ ∧ ∀ i Z, graphAt L i Z → groundLabelLayer T C K w i Z

def groundLabeledF (T C K w κ L : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let Z := Fin.last (n+1)
  functionOnF L κ ⊓ allQ (allQ (impQ (graphAtF (l L) i Z)
    (groundLabelLayerF (l T) (l C) (l K) (l w) i Z)))

theorem realize_groundLabeled (T C K w κ L : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundLabeledF T C K w κ L).Realize a v ↔
      groundLabeled (v T) (v C) (v K) (v w) (v κ) (v L) := by
  simp only [groundLabeledF,groundLabeled,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_functionOn,
    realize_graphAt,realize_groundLabelLayer,Fin.snoc_castSucc,Fin.snoc_last]

def groundCoordinateDecision (L i p d k : M) : Prop :=
  ∃ Z x a, graphAt L i Z ∧ graphAt p i x ∧ groundRestriction a d i ∧ atomLookup Z a x k

def groundCoordinateDecisionF (L i p d k : Fin n) : Code n :=
  let l := fun j : Fin n => j.castSucc.castSucc.castSucc
  let Z := (Fin.last n).castSucc.castSucc
  let x := (Fin.last (n+1)).castSucc
  let a := Fin.last (n+2)
  exQ (exQ (exQ (graphAtF (l L) (l i) Z ⊓ (graphAtF (l p) (l i) x ⊓
    (groundRestrictionF a (l d) (l i) ⊓ atomLookupF Z a x (l k))))))

theorem realize_groundCoordinateDecision (L i p d k : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCoordinateDecisionF L i p d k).Realize a v ↔
      groundCoordinateDecision (v L) (v i) (v p) (v d) (v k) := by
  simp only [groundCoordinateDecisionF,groundCoordinateDecision,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_groundRestriction,
    realize_atomLookup,Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem groundRules.labels (ht : groundRules T κ C w) {φ : Code (n+8)} {v : Fin n → M}
    (he : ∀ i t, graphAt T i t → ∃ U, groundRestriction U T i ∧
      groundRegularRecipe φ v K C w i U t) : ∃ L, groundLabeled T C K w κ L := by
  obtain ⟨L,hL,hL'⟩ := ground_uniformize κ (groundLabelLayerF 0 1 2 3 4 5) ![T,C,K,w] (by
    intro i hi
    obtain ⟨t,hit,_⟩ := ht.1.entry hi
    obtain ⟨U,hU,Q,S,b,A,D,m,Y,e,hQ,hS,_,ho,hY,_,ha⟩ := he i t hit
    have hs : groundHistoryOrder S Q T i := by
      intro z
      simp only [hS z,groundHistoryLE.congr (fun j hj => hU.at_iff ht.1 hj)]
    obtain ⟨Z,hZ⟩ := ha.labels ho.preorder
    simp only [realize_groundLabelLayer]
    exact ⟨Z,Q,S,Y,t,hQ,hs,hY,hit,hZ,fun _ hx _ hy => (ha.regular ho.preorder hx hy).exists⟩)
  simp only [realize_groundLabelLayer] at hL'
  exact ⟨L,hL,hL'⟩

theorem groundLabeled.layer (hl : groundLabeled T C K w κ L)
    (ht : groundRules T κ C w) (hc : groundAlphabet κ K C)
    (hf : groundPrefixStage P R T C w i Q S b F)
    (hz : graphAt L i Z) (hy : graphAt C i Y) (ht' : graphAt T i t) :
    groundRegularLabels Q S K Y Z t ∧ groundRegularComparisons Q S Y t := by
  obtain ⟨Q',S',Y',t',hq,hs,hy',ht'',h⟩ := hl.2 i Z hz
  obtain rfl := hc.1.single hy hy'
  obtain rfl := ht.1.single ht' ht''
  have eq : Q = Q' := extensionality fun p => (hf.histories p).trans (hq p).symm
  subst Q'
  have eq' : S = S' := extensionality fun p => (hf.relation p).trans (hs p).symm
  subst S'
  exact h

theorem groundLabeled.decision_dense (hl : groundLabeled T C K w κ L)
    (ht : groundRules T κ C w) (hc : groundAlphabet κ K C)
    (hh : groundHistories P κ C w) (hf : groundPrefixStage P R T C w i Q S b F)
    (hi : belongs i κ) (hp : belongs p P) (hd : belongs d P) :
    ∃ r, graphAt R r d ∧ ∃ k, belongs k K ∧ groundCoordinateDecision L i p r k := by
  obtain ⟨x,hx,_⟩ := ((hh p).mp hp).1.1.entry hi
  obtain ⟨Y,hy,hxY⟩ := ((hh p).mp hp).1.2 _ _ hx
  obtain ⟨Z,hz,_⟩ := hl.1.entry hi
  obtain ⟨t,ht',_⟩ := ht.1.entry hi
  obtain ⟨a,ha,hda,_⟩ := hf.proj.graph.2 d hd
  obtain ⟨c,hca,k,hk,hkc⟩ := (hl.layer ht hc hf hz hy ht').1.dense hxY ha
  obtain ⟨r,hrd,hrc⟩ := hf.proj.lift hda hca
  exact ⟨r,hrd,k,hk,Z,x,c,hz,hx,hf.restrict.2 _ _ hrc,hkc⟩

theorem groundCoordinateDecision.read (hd : groundCoordinateDecision L i p d k)
    (hl : groundLabeled T C K w κ L) (ht : groundRules T κ C w) (hc : groundAlphabet κ K C)
    (hh : groundHistories P κ C w) (hf : groundPrefixStage P R T C w i Q S b F)
    (hz : graphAt L i Z) (hy : graphAt C i Y) (ht' : graphAt T i t)
    {v a x : M} (hp : belongs p P) (hd' : belongs d P)
    (hx : graphAt p i x) (hva : graphAt F v a) (hle : groundHistoryLE T i v d) :
    atomLookup Z a x k := by
  obtain ⟨Z',x',c,hz',hx',hc',hk⟩ := hd
  obtain rfl := hl.1.single hz hz'
  obtain rfl := ((hh p).mp hp).1.1.single hx hx'
  have hdc := (hf.restrict.at_iff hh hd' c).mpr hc'
  have ha := hf.restrict.2 v a hva
  have hsub : isSubset i i := fun _ h => h
  have hle' := hle.restrict hsub ha hc'
  have haQ := hf.proj.graph.value ((show functionOn F P from ⟨Q,hf.proj.graph⟩).domain hva) hva
  exact (hl.layer ht hc hf hz hy ht').1.mono
    ((hf.relation.at_iff a c).mpr ⟨haQ,hf.proj.graph.value hd' hdc,hle'⟩) hk

end Michael.Internal
