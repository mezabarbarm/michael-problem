module

public import Michael.Ultra.GroundUltraPureDense
public import Michael.Ultra.GroundTreeOrder
public import Michael.First.GroundLabelPackets
public import Michael.Forcing.GroundCapturedFunctions

/-! # Pure decisions for a row whose alphabet is fixed by the incoming edge -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω U w L P R T B W i s v T0 : M} {n : ℕ}

def groundPureRow (R T0 B W i Q Y : M) : Prop :=
  ∀ p, graphAt R p Q → ∃ q, graphAt R q p ∧ groundDecision R T0 B W i q Y

def groundPureRowF (R T0 B W i Q Y : Fin n) : Code n :=
  let l (j : Fin n) := j.castSucc.castSucc
  let p := (Fin.last n).castSucc
  let q := Fin.last (n+1)
  allQ <| impQ (graphAtF R.castSucc (Fin.last n) Q.castSucc) <|
    exQ <| graphAtF (l R) q p ⊓ groundDecisionF (l R) (l T0) (l B) (l W) (l i) q (l Y)

omit [M ⊨ ZFC.theory] in
theorem realize_groundPureRow (R T0 B W i Q Y : Fin n) (e : Empty → M) (u : Fin n → M) :
    (groundPureRowF R T0 B W i Q Y).Realize e u ↔ groundPureRow (u R) (u T0) (u B) (u W) (u i) (u Q) (u Y) := by
  simp only [groundPureRowF,groundPureRow,allQ,exQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_ex,BoundedFormula.realize_imp,BoundedFormula.realize_inf,
    realize_graphAt,realize_groundDecision,Fin.snoc_last,Fin.snoc_castSucc]

theorem groundUltraTree.edge_decide (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hu : ultrafilterOn Ω U) (hp : groundUltraTrees Ω w L U P)
    (hr : groundInclusionOrder P R) (ho : preorderOn P R)
    (hTT0 : graphAt R T T0)
    (hD : groundDecisionTable R T0 w B W)
    (hwidth : ∀ i j q Y, belongs i w → isSuccessor i j → groundDecision R T0 B W i q Y → embeds Y j)
    (hsub : ∀ i e m A q Y r, belongs i w → groundDecision R T0 B W i q Y →
      groundUltraTree Ω w L U r q → graphAt r i e → pairCode e m A → isSubset Y A)
    (hΩ : groundUltraEntries w Ω)
    {e j : M} (hv : belongs v T) (hi : belongs i w) (hij : isSuccessor i j)
    (hvi : graphAt v i e) :
    ∃ Q Y, groundUltraTree Ω w L U v Q ∧ isSubset Q T ∧ embeds Y j ∧
      groundPureRow R T0 B W i Q Y := by
  obtain ⟨K,hK,hKT,hback⟩ := hT.prune hv
  have hKp := (hp K).mpr ⟨v,hK⟩
  have hKle := ho.2.2 K T T0 ((hr.at_iff K T).mpr ⟨hKp,(hp T).mpr ⟨s,hT⟩,hKT⟩) hTT0
  have hD' := hD.strengthen ho hKle
  obtain ⟨nl,hnl,hvl⟩ := (hT.2 v hv).2.1.1
  have heΩ := hvl.value ((show functionOn v nl from ⟨_,hvl⟩).domain hvi) hvi
  obtain ⟨m,A,hpair,hrow⟩ := (hΩ e).mp heΩ
  obtain ⟨C,hC⟩ := ground_powerset A
  obtain ⟨D,hD0,_⟩ := ground_possibilities R K B W i
  have hDC : isSubset D C := by
    intro Y hY
    obtain ⟨q,hq⟩ := (hD0 Y).mp hY
    obtain ⟨hqp,_,hqK⟩ := (hr.at_iff q K).mp hq.1
    obtain ⟨r,hrt⟩ := (hp q).mp hqp
    have hvR := ((hback r).mp (hqK r hrt.1)).2
    exact (hC Y).mpr (hsub i e m A q Y r hi ⟨ho.2.2 _ _ _ hq.1 hKle,hq.2⟩
      hrt (hvi.mono hvR) hpair)
  obtain ⟨Q,Y,hQ,hQK,_,hYY⟩ := hK.pure_dense hw hu hp hr (hD' i hi) hD0
    ((groundFinite.powerset hw hrow.2.2.1 hC).of_subset hDC) ho hK.1
  have hQp := (hp Q).mpr ⟨v,hQ⟩
  have hQK' := (hr.at_iff Q K).mpr ⟨hQp,hKp,hQK⟩
  have pure : groundPureRow R T0 B W i Q Y := by
    intro p hpR
    obtain ⟨q,hqp,hqY⟩ := hYY p hpR
    exact ⟨q,hqp,ho.2.2 _ _ _ hqY.1 hKle,hqY.2⟩
  obtain ⟨q,_,hq⟩ := pure Q (ho.1 Q hQp)
  exact ⟨Q,Y,hQ,fun x hx => hKT x (hQK x hx),hwidth i j q Y hi hij hq,pure⟩

end Michael.Internal
