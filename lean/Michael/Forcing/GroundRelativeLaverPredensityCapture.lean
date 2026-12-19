module

public import Michael.Forcing.GroundRelativeLaverPredensitySequenceNames

/-!
# Reading every checked-valued function in the hull

The index set is not required to be countable; only names actually in
the hull matter. The argument is in the old model, before choosing any
generic. The conclusion is then available for every master of that hull.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}


variable {X c f q : M} {ho : forcingOrder P R c}

def groundWordCaptureAt (P R c w X f U : M) : Prop :=
  groundName P f → ∀ b d, checkedName P c w b → checkedName P c X d →
    groundForces P R (functionGraphF (0 : Fin 3) 1 2) c ![f,b,d] →
    ∀ q, groundMasterOn P R U q → ∀ r, graphAt R r q → ∀ i, belongs i w → belongs i U →
      ∀ y, belongs y X → ∀ a z, checkedName P c i a → checkedName P c y z →
        groundForcedGraph P R r f a z → belongs y U

def groundWordCaptureAtF {n : ℕ} (P R c w X f U : Fin n) : Code n :=
  groundReindex (impQ (groundNameF 0 5) (allQ (allQ
    (impQ (checkedNameF 0 2 3 7) (impQ (checkedNameF 0 2 4 8)
    (impQ (groundForcesF (functionGraphF (0 : Fin 3) 1 2) 0 1 2 ![5,7,8])
    (allQ (impQ (groundMasterOnF 0 1 6 9) (allQ (impQ (graphAtF 1 10 9)
    (allQ (impQ (belongsF 11 3) (impQ (belongsF 11 6) (allQ (impQ (belongsF 12 4)
    (allQ (allQ (impQ (checkedNameF 0 2 11 13) (impQ (checkedNameF 0 2 12 14)
    (impQ (groundForcedGraphF 0 1 10 5 13 14) (belongsF 12 6)))))))))))))))))))))
    ![P,R,c,w,X,f,U]

theorem realize_groundWordCaptureAt {n : ℕ} (P R c w X f U : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundWordCaptureAtF P R c w X f U).Realize a v ↔
      groundWordCaptureAt (v P) (v R) (v c) (v w) (v X) (v f) (v U) := by
  simp only [groundWordCaptureAtF,groundWordCaptureAt,realize_groundReindex,allQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_groundName,realize_checkedName,
    realize_groundForces,realize_groundMasterOn,realize_graphAt,realize_belongs,realize_groundForcedGraph]
  refine imp_congr_right fun _ => forall_congr' fun b => forall_congr' fun d =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr ?_ Iff.rfl
  apply iff_of_eq
  congr 1
  funext i; fin_cases i <;> rfl

variable [Countable M]

theorem groundClosedSets.word_capture (hw : omegaSet w) (ha : groundParameters P R A)
    (ho : forcingOrder P R c) (hx : isSubset X A) :
    groundClosedSets w A (fun U => ∀ f, belongs f U → groundWordCaptureAt P R c w X f U) := by
  have h := groundClosedSets.indexed hw A A (groundWordCaptureAtF 0 1 2 3 4 5 6)
    ![P,R,c,w,X] (groundWordCaptureAt P R c w X)
    (fun _ _ => realize_groundWordCaptureAt _ _ _ _ _ _ _ _ _) (by
      intro f _
      by_cases hf : groundName P f ∧ groundForces P R (functionGraphF (0 : Fin 3) 1 2) c
        ![f,(ho.check w).val,(ho.check X).val]
      · let N : GroundName P := ⟨f,hf.1⟩
        have hfn : ho.forcesFunction c N w X := hf.2
        obtain ⟨T,hT,hdec⟩ := hfn.table
        apply (groundClosedSets.decisions hw ha ho hx hT).imp
        intro U _ _ hU _ _ _ _ _ _ q hmq r hr i hi hiU y hy a z hai hzy hval
        rw [hai.unique (ho.checked i),hzy.unique (ho.checked y)] at hval
        have hrP := (ho.2.1 _ _ hr).1
        exact hU q hmq i hi hiU r hr y
          ⟨ho.2.2.2.2 _ hrP,hy,(hdec _ hrP _ hi _ hy).mpr hval⟩
      · apply (groundClosedSets.constant hw (ha.1 _ ho.2.2.2.1)).imp
        intro U _ _ _ hn b d hb hd hv
        rw [hb.unique (ho.checked w),hd.unique (ho.checked X)] at hv
        exact (hf ⟨hn,hv⟩).elim)
  exact h.imp (fun U hu _ h' f hf => h' f (hu _ hf) hf)

omit [Countable M] in
theorem groundWordCaptureAt.value {N : GroundName P}
    (h : groundWordCaptureAt P R c w X N.val U) (hfn : ho.forcesFunction c N w X)
    (hm : groundMasterOn P R U q) {G : Set M} (hg : GroundGeneric P R G) (hq : q ∈ G)
    {k : M} (hk : belongs k w) (hku : belongs k U)
    {y : hg.Extension ho.preorder} (hy : graphAt (hg.interpret ho.preorder N) (hg.embed ho k) y) :
    belongs y (hg.embed ho U) := by
  have hfun := (hg.function_iff ho N w X).mpr ⟨c,hg.top_mem ho,hfn⟩
  obtain ⟨z,hz,rfl⟩ := (hg.belongs_embed_iff ho y X).mp
    (hfun.value ((hg.embed_mem ho k w).mpr hk) hy)
  obtain ⟨p,hp,hz'⟩ := (hg.value_iff ho N k z).mp hy
  obtain ⟨r,_,hrq,hrp⟩ := hg.directed hq hp
  apply (hg.embed_mem ho z U).mpr
  apply h N.property _ _ (ho.checked w) (ho.checked X) hfn q hm r hrq k hk hku z hz
    _ _ (ho.checked k) (ho.checked z)
  exact groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
    (v := ![N.val,(ho.check k).val,(ho.check z).val]) hz' ho.preorder hrp

end Michael.Internal
