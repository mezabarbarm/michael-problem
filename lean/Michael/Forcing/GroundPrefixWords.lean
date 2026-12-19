module

public import Michael.Forcing.GroundRelativeLaverPredensityFamily

/-!
# An internal test for word tables

The semantic definition quantifies over external generics. To collect a
family inside the ground, replace this quantifier by the forcing relation
for a fixed first-order formula. The formula quantifies over all relation
codes for the active quotient, since their graph entries determine the
word predicate.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] {k : ℕ}
variable {P R t π S L w b B W A N Y I x a : M}

def groundFilterCode (P t I : M) : Prop :=
  groundName P I ∧ ∀ z s, graphAt I z s ↔ belongs s P ∧ checkedName P t s z

def groundFilterCodeF (P t I : Fin k) : Code k := groundReindex
  (groundNameF 0 2 ⊓ allQ (allQ (iffQ (graphAtF 2 3 4)
    (belongsF 4 0 ⊓ checkedNameF 0 1 4 3)))) ![P,t,I]

theorem realize_groundFilterCode (P t I : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundFilterCodeF P t I).Realize e u ↔ groundFilterCode (u P) (u t) (u I) := by
  simp only [groundFilterCodeF,groundFilterCode,realize_groundReindex,allQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_iff,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs,realize_groundName,realize_checkedName]
  rfl

def groundPrefixStatement : Code 9 :=
  allQ (impQ (groundReindex groundActiveOrderF ![6,1,7,9]) (groundRowWordF 0 9 2 3 4 5 8))

theorem realize_groundPrefixStatement [M ⊨ ZFC.theory] (e : Empty → M) (u : Fin 9 → M) :
    groundPrefixStatement.Realize e u ↔ ∀ Z, groundActiveOrder (u 6) (u 1) (u 7) Z →
      groundRowWord (u 0) Z (u 2) (u 3) (u 4) (u 5) (u 8) := by
  simp only [groundPrefixStatement,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_groundReindex,realize_groundActiveOrder,realize_groundRowWord]
  rfl

def groundPrefixAssert (P R a w L b B W x π I N : M) : Prop :=
  groundForces P R groundPrefixStatement a ![w,L,b,B,W,x,π,I,N]

def groundPrefixAssertF (P R a w L b B W x π I N : Fin k) : Code k :=
  groundForcesF groundPrefixStatement P R a ![w,L,b,B,W,x,π,I,N]

theorem realize_groundPrefixAssert (P R a w L b B W x π I N : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundPrefixAssertF P R a w L b B W x π I N).Realize e u ↔
      groundPrefixAssert (u P) (u R) (u a) (u w) (u L) (u b) (u B) (u W) (u x) (u π) (u I) (u N) := by
  rw [groundPrefixAssertF,realize_groundForces,groundPrefixAssert]
  have h : u ∘ ![w,L,b,B,W,x,π,I,N] = ![u w,u L,u b,u B,u W,u x,u π,u I,u N] := by
    funext i; fin_cases i <;> rfl
  rw [h]

def groundPrefixRead (P R t a w L b B W x π I N : M) : Prop :=
  ∃ w' L' b' B' W' x' π', checkedName P t w w' ∧ checkedName P t L L' ∧
    checkedName P t b b' ∧ checkedName P t B B' ∧ checkedName P t W W' ∧
    checkedName P t x x' ∧ checkedName P t π π' ∧ groundPrefixAssert P R a w' L' b' B' W' x' π' I N

def groundPrefixReadF (P R t a w L b B W x π I N : Fin k) : Code k := groundReindex
  (exQ (exQ (exQ (exQ (exQ (exQ (exQ (checkedNameF 0 2 4 13 ⊓ (checkedNameF 0 2 5 14 ⊓
    (checkedNameF 0 2 6 15 ⊓ (checkedNameF 0 2 7 16 ⊓ (checkedNameF 0 2 8 17 ⊓
    (checkedNameF 0 2 9 18 ⊓ (checkedNameF 0 2 10 19 ⊓
      groundPrefixAssertF 0 1 3 13 14 15 16 17 18 19 11 12))))))))))))))
  ![P,R,t,a,w,L,b,B,W,x,π,I,N]

theorem realize_groundPrefixRead (P R t a w L b B W x π I N : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundPrefixReadF P R t a w L b B W x π I N).Realize e u ↔
      groundPrefixRead (u P) (u R) (u t) (u a) (u w) (u L) (u b) (u B) (u W) (u x) (u π)
        (u I) (u N) := by
  simp only [groundPrefixReadF,groundPrefixRead,realize_groundReindex,exQ,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_checkedName,realize_groundPrefixAssert]
  rfl

variable [M ⊨ ZFC.theory]

theorem groundFilterCode.read (h : groundFilterCode P t I) (ho : forcingOrder P R t)
    (G : Set M) (hg : GroundGeneric P R G) (a : M) :
    belongs (hg.embed ho a) (hg.interpret ho.preorder ⟨I,h.1⟩) ↔ a ∈ G := by
  rw [hg.belongs_iff_entry ho.preorder]
  constructor
  · rintro ⟨p,hp,z,hz,e⟩
    obtain rfl := (hg.checked_eq ho (ho.checked a) (((h.2 _ _).mp hz).2)).mp e
    exact hp
  · intro ha
    exact ⟨a,ha,_,(h.2 _ _).mpr ⟨hg.domain ha,ho.checked a⟩,rfl⟩

theorem groundPrefixRead.iff [Countable M] (ho : forcingOrder P R t)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L)
    (hI : groundFilterCode P t I) (ha : belongs a P) (V : GroundName P) :
    groundPrefixRead P R t a w L b B W x π I V.val ↔
    ∀ (G : Set M) (hg : GroundGeneric P R G), a ∈ G →
      ∀ Q' Z', GroundFactor hg ho π S L Q' Z' →
        groundRowWord (hg.embed ho w) Z' (hg.embed ho b) (hg.embed ho B)
          (hg.embed ho W) (hg.embed ho x) (hg.interpret ho.preorder V) := by
  let u : Fin 9 → GroundName P := ![ho.check w,ho.check L,ho.check b,ho.check B,ho.check W,
    ho.check x,ho.check π,⟨I,hI.1⟩,V]
  have eq : groundPrefixRead P R t a w L b B W x π I V.val ↔
      groundForces P R groundPrefixStatement a (Subtype.val ∘ u) := by
    have eq' : (Subtype.val ∘ u) = ![(ho.check w).val,(ho.check L).val,(ho.check b).val,
        (ho.check B).val,(ho.check W).val,(ho.check x).val,(ho.check π).val,I,V.val] := by
      funext j; fin_cases j <;> rfl
    rw [eq']
    constructor
    · rintro ⟨w',L',b',B',W',x',π',hw,hL,hb,hB,hW,hx,hπ',h⟩
      rw [hw.unique (ho.checked w),hL.unique (ho.checked L),hb.unique (ho.checked b),
        hB.unique (ho.checked B),hW.unique (ho.checked W),hx.unique (ho.checked x),
        hπ'.unique (ho.checked π)] at h
      exact h
    · intro h
      exact ⟨_,_,_,_,_,_,_,ho.checked w,ho.checked L,ho.checked b,ho.checked B,
        ho.checked W,ho.checked x,ho.checked π,h⟩
  rw [eq,groundForces_iff_generics ho.preorder ha]
  refine forall_congr' fun G => forall_congr' fun hg => imp_congr_right fun _ => ?_
  let _ := hg.zfc ho
  rw [realize_groundPrefixStatement]
  constructor
  · intro h Q' Z' f
    exact h Z' (f.active_order (hI.read ho G hg))
  · intro h Z hZ
    obtain ⟨Q',Z',f⟩ := hπ.factor hl hg ho
    exact (h _ _ f).change_order fun r s =>
      (f.active_order (hI.read ho G hg) r s).trans (hZ r s).symm


def groundPrefixExact (P R t w B z D : M) : Prop :=
  ∀ d, belongs d P → ∀ i, belongs i w → ∀ y, belongs y B →
    (atomLookup D d i y ↔ ∃ v u, checkedName P t i v ∧ checkedName P t y u ∧
      groundForcedGraph P R d z v u)

def groundPrefixExactF (P R t w B z D : Fin k) : Code k := groundReindex
  (allQ (impQ (belongsF 7 0) (allQ (impQ (belongsF 8 3) (allQ (impQ (belongsF 9 4)
    (iffQ (atomLookupF 6 7 8 9) (exQ (exQ (checkedNameF 0 2 8 10 ⊓
      (checkedNameF 0 2 9 11 ⊓ groundForcedGraphF 0 1 7 5 10 11)))))))))))
  ![P,R,t,w,B,z,D]

omit [M ⊨ ZFC.theory] in
theorem realize_groundPrefixExact (P R t w B z D : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundPrefixExactF P R t w B z D).Realize e u ↔
      groundPrefixExact (u P) (u R) (u t) (u w) (u B) (u z) (u D) := by
  simp only [groundPrefixExactF,groundPrefixExact,realize_groundReindex,allQ,impQ,iffQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_iff,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
    realize_atomLookup,realize_checkedName,realize_groundForcedGraph]
  rfl

def groundPrefixWords (P R t π w L b B W A N Y : M) : Prop :=
  (∀ x, belongs x A ↔ graphAt L x b) ∧ functionOn N A ∧ functionOn Y A ∧
    (∀ x z, graphAt N x z → groundName P z) ∧
    (∀ x a D, graphAt π x a → graphAt Y x D →
      groundDecisionTable R a w B D ∧ groundFiniteRows R a w B D) ∧
    (∀ x z D, graphAt N x z → graphAt Y x D → groundPrefixExact P R t w B z D) ∧
    ∃ I, groundFilterCode P t I ∧ ∀ x a z, graphAt π x a → graphAt N x z →
      groundPrefixRead P R t a w L b B W x π I z

def groundPrefixWordsF (P R t π w L b B W A N Y : Fin k) : Code k := groundReindex
  (allQ (iffQ (belongsF 12 9) (graphAtF 5 12 6)) ⊓ (functionOnF 10 9 ⊓ (functionOnF 11 9 ⊓
    (allQ (allQ (impQ (graphAtF 10 12 13) (groundNameF 0 13))) ⊓
    (allQ (allQ (allQ (impQ (graphAtF 3 12 13) (impQ (graphAtF 11 12 14)
      (groundDecisionTableF 1 13 4 7 14 ⊓ groundFiniteRowsF 1 13 4 7 14))))) ⊓
    (allQ (allQ (allQ (impQ (graphAtF 10 12 13) (impQ (graphAtF 11 12 14)
      (groundPrefixExactF 0 1 2 4 7 13 14))))) ⊓
    exQ (groundFilterCodeF 0 2 12 ⊓ allQ (allQ (allQ (impQ (graphAtF 3 13 14)
      (impQ (graphAtF 10 13 15) (groundPrefixReadF 0 1 2 14 4 5 6 7 8 13 3 12 15))))))))))))
  ![P,R,t,π,w,L,b,B,W,A,N,Y]

omit [M ⊨ ZFC.theory] in
theorem realize_groundPrefixWords (P R t π w L b B W A N Y : Fin k) (e : Empty → M) (u : Fin k → M) :
    (groundPrefixWordsF P R t π w L b B W A N Y).Realize e u ↔
      groundPrefixWords (u P) (u R) (u t) (u π) (u w) (u L) (u b) (u B) (u W) (u A) (u N) (u Y) := by
  simp only [groundPrefixWordsF,groundPrefixWords,realize_groundReindex,allQ,impQ,iffQ,exQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_iff,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_belongs,
    realize_graphAt,realize_functionOn,realize_groundName,realize_groundFiniteRows,
    realize_groundDecisionTable,realize_groundPrefixExact,realize_groundFilterCode,
    realize_groundPrefixRead]
  rfl

theorem groundPrefixWords.iff [Countable M] (ho : forcingOrder P R t)
    (hπ : GroundProjection π S L P R) (hl : preorderOn S L) :
    groundPrefixWords P R t π w L b B W A N Y ↔ groundWordTables ho π S L w b B W A N Y := by
  have ha : ∀ x a, graphAt π x a → belongs a P := fun x a h =>
    hπ.graph.value ((show functionOn π S from ⟨P,hπ.graph⟩).domain h) h
  constructor
  · rintro ⟨hd,hN,hY,hn,hf,he,I,hI,hr⟩
    refine ⟨⟨hd,hN,hn,?_⟩,hY,hf,?_⟩
    · intro x a hxa V hx
      exact (groundPrefixRead.iff ho hπ hl hI (ha x a hxa) V).mp (hr x a V.val hxa hx)
    · intro x V hx D hD d hd' i hi y hy
      rw [he x V.val D hx hD d hd' i hi y hy]
      constructor
      · rintro ⟨v,u,hv,hu,h⟩
        rw [hv.unique (ho.checked i),hu.unique (ho.checked y)] at h
        exact h
      · intro h
        exact ⟨_,_,ho.checked i,ho.checked y,h⟩
  · intro h
    obtain ⟨I,hi,he⟩ := ho.generic_name
    have hI : groundFilterCode P t I := ⟨hi,he⟩
    refine ⟨h.dom,h.graph,h.tables,h.name,h.finite,?_,I,hI,?_⟩
    · intro x z D hz hD d hd i hi' y hy
      rw [h.exactAt x ⟨z,h.name x z hz⟩ hz D hD d hd i hi' y hy]
      constructor
      · intro h'
        exact ⟨_,_,ho.checked i,ho.checked y,h'⟩
      · rintro ⟨v,u,hv,hu,h'⟩
        rw [hv.unique (ho.checked i),hu.unique (ho.checked y)] at h'
        exact h'
    · intro x a z hxa hz
      let V : GroundName P := ⟨z,h.name x z hz⟩
      exact (groundPrefixRead.iff ho hπ hl hI (ha x a hxa) V).mpr (h.read x a hxa V hz)


end Michael.Internal
