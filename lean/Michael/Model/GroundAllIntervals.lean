module

public import Michael.Model.GroundQuotientLimitReduction
public import Michael.Forcing.GroundPrefixBanks

/-!
# All quotient bases at once

For a fixed old endpoint, quantify simultaneously over every shorter
base and every external generic there. Express this as a single internal
formula by forcing the Laver assertion about the genuine quotient.
This is needed before induction on the endpoint in an ill-founded model.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {T C w W I κ K P R b S L π j β : M}

private def intervalViewF : Code 7 :=
  allQ (iffQ (belongsF 7 5) (belongsF 7 0 ⊓
    exQ (graphAtF 2 7 8 ⊓ belongsF 8 3))) ⊓
  allQ (allQ (iffQ (graphAtF 6 7 8) (belongsF 7 5 ⊓
    (belongsF 8 5 ⊓ graphAtF 1 7 8))))

private theorem realize_intervalView (v : Fin 7 → M) :
    intervalViewF.Realize default v ↔
      groundQuotientView (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) := by
  simp only [intervalViewF,groundQuotientView,allQ,exQ,iffQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_iff,realize_belongs,realize_graphAt]
  rfl

private def intervalStatement : Code 5 :=
  allQ (allQ (impQ intervalViewF (groundLaverF 5 6 4)))

private theorem realize_intervalStatement (v : Fin 5 → M) :
    intervalStatement.Realize default v ↔
      ∀ Q Z, groundQuotientView (v 0) (v 1) (v 2) (v 3) Q Z → groundLaver Q Z (v 4) := by
  simp only [intervalStatement,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_intervalView,realize_groundLaver]
  rfl

private def intervalAssertF (P R b S L π J w : Fin n) : Code n :=
  groundForcesF intervalStatement P R b ![S,L,π,J,w]

private theorem realize_intervalAssert (P R b S L π J w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (intervalAssertF P R b S L π J w).Realize e v ↔
      groundForces (v P) (v R) intervalStatement (v b) ![v S,v L,v π,v J,v w] := by
  rw [intervalAssertF,realize_groundForces]
  have h : v ∘ ![S,L,π,J,w] = ![v S,v L,v π,v J,v w] := by
    funext i; fin_cases i <;> rfl
  rw [h]

private def intervalRead (P R b S L π w : M) : Prop :=
  ∃ s l p J u, checkedName P b S s ∧ checkedName P b L l ∧ checkedName P b π p ∧
    groundFilterCode P b J ∧ checkedName P b w u ∧
    groundForces P R intervalStatement b ![s,l,p,J,u]

private def intervalReadF (P R b S L π w : Fin n) : Code n := groundReindex
  (exQ (exQ (exQ (exQ (exQ (checkedNameF 0 2 3 7 ⊓ (checkedNameF 0 2 4 8 ⊓
    (checkedNameF 0 2 5 9 ⊓ (groundFilterCodeF 0 2 10 ⊓ (checkedNameF 0 2 6 11 ⊓
      intervalAssertF 0 1 2 7 8 9 10 11)))))))))) ![P,R,b,S,L,π,w]

private theorem realize_intervalRead (P R b S L π w : Fin n) (e : Empty → M) (v : Fin n → M) :
    (intervalReadF P R b S L π w).Realize e v ↔
      intervalRead (v P) (v R) (v b) (v S) (v L) (v π) (v w) := by
  simp only [intervalReadF,intervalRead,realize_groundReindex,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_checkedName,realize_groundFilterCode,realize_intervalAssert]
  rfl

variable [M ⊨ ZFC.theory] [Countable M]

private theorem intervalRead.iff (ho : forcingOrder P R b)
    (hp : GroundProjection π S L P R) (hl : preorderOn S L) :
    intervalRead P R b S L π w ↔
      ∀ G (hg : GroundGeneric P R G) Q Z, GroundFactor hg ho π S L Q Z →
        groundLaver Q Z (hg.embed ho w) := by
  have test (J : M) (hj : groundFilterCode P b J) :
      groundForces P R intervalStatement b
        ![(ho.check S).val,(ho.check L).val,(ho.check π).val,J,(ho.check w).val] ↔
      ∀ G (hg : GroundGeneric P R G) Q Z, GroundFactor hg ho π S L Q Z →
        groundLaver Q Z (hg.embed ho w) := by
    let u : Fin 5 → GroundName P := ![ho.check S,ho.check L,ho.check π,⟨J,hj.1⟩,ho.check w]
    have eq : Subtype.val ∘ u =
        ![(ho.check S).val,(ho.check L).val,(ho.check π).val,J,(ho.check w).val] := by
      funext i; fin_cases i <;> rfl
    rw [← eq,groundForces_iff_generics ho.preorder ho.2.2.2.1]
    refine forall_congr' fun G => forall_congr' fun hg => ?_
    let _ := hg.zfc ho
    have hJ (v : hg.Extension ho.preorder) :
        belongs v (hg.interpret ho.preorder ⟨J,hj.1⟩) ↔ ∃ a ∈ G, v = hg.embed ho a := by
      rw [hg.belongs_iff_entry ho.preorder]
      constructor
      · rintro ⟨s,hs,z,hz,rfl⟩
        have hc := ((hj.2 z s).mp hz).2
        exact ⟨s,hs,(hg.checked_eq ho hc (ho.checked s)).mpr rfl⟩
      · rintro ⟨p,hp',rfl⟩
        exact ⟨p,hp',_,(hj.2 _ _).mpr ⟨hg.domain hp',ho.checked p⟩,rfl⟩
    rw [realize_intervalStatement]
    exact ⟨fun h Q Z f => h (hg.top_mem ho) Q Z (f.view hJ),
      fun h _ Q Z v => h Q Z (GroundFactor.of_view hp hl hJ v)⟩
  constructor
  · rintro ⟨s,l,p,J,u,hs,hl',hp',hJ,hu,h⟩
    rw [hs.unique (ho.checked S),hl'.unique (ho.checked L),hp'.unique (ho.checked π),
      hu.unique (ho.checked w)] at h
    exact (test J hJ).mp h
  · intro h
    obtain ⟨J,hJ,he⟩ := ho.generic_name
    exact ⟨_,_,_,J,_,ho.checked S,ho.checked L,ho.checked π,⟨hJ,he⟩,ho.checked w,
      (test J ⟨hJ,he⟩).mpr h⟩

/-- All genuine quotients at endpoint j, allowing arbitrary old tops and
every base generic. The trivial interval of length zero is automatic. -/
def groundIntervalsAt (T C w j : M) : Prop :=
  ∀ i, belongs i j → ∀ P R b S L π, groundLayer T C w i P R →
    groundLayer T C w j S L → groundHistoryProjection π S P i →
    ∀ (ho : forcingOrder P R b) G (hg : GroundGeneric P R G) Q Z,
      GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w)

private def intervalsAtF : Code 4 :=
  allQ (impQ (belongsF 4 3) (allQ (allQ (allQ (allQ (allQ (allQ
    (impQ (groundLayerF 0 1 2 4 5 6) (impQ (groundLayerF 0 1 2 3 8 9)
    (impQ (groundHistoryProjectionF 10 8 5 4) (impQ (forcingOrderF 5 6 7)
    (intervalReadF 5 6 7 8 9 10 2))))))))))))

private theorem realize_intervalsAt
    (hs : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hj : belongs j κ) :
    intervalsAtF.Realize default (Fin.snoc ![T,C,w] j) ↔ groundIntervalsAt T C w j := by
  simp only [intervalsAtF,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_belongs,realize_groundLayer,realize_groundHistoryProjection,realize_forcingOrder,
    realize_intervalRead]
  change (∀ i, belongs i j → ∀ P R b S L π, groundLayer T C w i P R →
    groundLayer T C w j S L → groundHistoryProjection π S P i →
    forcingOrder P R b → intervalRead P R b S L π w) ↔ _
  refine forall_congr' fun i => imp_congr_right fun hi =>
    forall_congr' fun P => forall_congr' fun R => forall_congr' fun b =>
    forall_congr' fun S => forall_congr' fun L => forall_congr' fun π =>
    imp_congr_right fun hP => imp_congr_right fun hS => imp_congr_right fun hπ => ?_
  have hκ := hs.second.cardinal.1
  have hjo := hκ.member hj
  have hπ' := hπ.projection hs.omega hs.alphabet ht (hκ.1 j hj) (hjo.1 _ hi)
    (hjo.member hi).1 hS.1 hP.1 hS.2 hP.2
  obtain ⟨S',L',c,hS',hL',_,ho'⟩ := ht.order hs.alphabet (hκ.1 j hj) hjo.1
  obtain ⟨rfl,rfl⟩ := hS.unique ⟨hS',hL'⟩
  exact ⟨fun a ho => (intervalRead.iff ho hπ' ho'.preorder).mp (a ho),
    fun a ho => (intervalRead.iff ho hπ' ho'.preorder).mpr (a ho)⟩

def groundAllIntervals (T C w β : M) : Prop :=
  ∀ j, belongs j β → groundIntervalsAt T C w j

omit [Countable M] in
theorem groundAllIntervals.prefixes (h : groundAllIntervals T C w β) :
    groundPrefixIntervals T C w β :=
  fun i j hi hj P R b hp _ ho S L π hl hπ => h j hj i hi P R b S L π hp hl hπ ho

theorem groundAllIntervals.first_failure
    (hs : groundIndexSystem w W K κ I C) (ht : groundRules T κ C w)
    (hn : ¬ groundAllIntervals T C w κ) :
    ∃ β, belongs β κ ∧ ¬ groundIntervalsAt T C w β ∧ groundAllIntervals T C w β := by
  obtain ⟨D,hD⟩ := ground_separate κ (notQ intervalsAtF) ![T,C,w]
  have eq (j : M) (hj : belongs j κ) : belongs j D ↔ ¬ groundIntervalsAt T C w j := by
    rw [hD,notQ,BoundedFormula.realize_not,realize_intervalsAt hs ht hj]
    exact and_iff_right hj
  unfold groundAllIntervals at hn
  push Not at hn
  obtain ⟨i,hi,hni⟩ := hn
  obtain ⟨β,hβ,hmin⟩ := ground_minimal (show ∃ j, belongs j D from ⟨i,(eq i hi).mpr hni⟩)
  have hβκ := ((hD β).mp hβ).1
  refine ⟨β,hβκ,(eq β hβκ).mp hβ,?_⟩
  exact fun j hj => by_contra fun hn' =>
    hmin j hj ((eq j (hs.second.cardinal.1.1 _ hβκ _ hj)).mpr hn')

omit [Countable M] in
theorem groundAllIntervals.fixed (h : groundAllIntervals T C w β)
    (hβo : ordinalSet β) {i : M} (hi : belongs i β)
    (hP : groundLayer T C w i P R) {G : Set M} (hg : GroundGeneric P R G)
    (ho : forcingOrder P R b) (j : M) (hj : belongs j β) (hij : isSubset i j) :
    ∀ S L π Q Z, groundLayer T C w j S L → groundHistoryProjection π S P i →
      GroundFactor hg ho π S L Q Z → groundLaver Q Z (hg.embed ho w) := by
  intro S L π Q Z hS hπ hf
  rcases ground_ordinal_compare (hβo.member hi) (hβo.member hj) with hlt|rfl|hlt
  · exact h j hj i hlt P R b S L π hP hS hπ ho G hg Q Z hf
  · exact hf.history_self_laver hP hS hπ
  · exact (ground_not_self j (hij j hlt)).elim

end Michael.Internal
