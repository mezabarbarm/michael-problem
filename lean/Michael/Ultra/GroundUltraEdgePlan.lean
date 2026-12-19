module

public import Michael.Ultra.GroundUltraEdgeDecide
public import Michael.Ultra.GroundUltraAncestorFusion

/-! # The definable simultaneous plan of pure subtree decisions -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω U w L P R T B W s T0 Q F J : M} {n : ℕ}

def groundEdgeChoice (Ω w L U R T0 T B W v V Y : M) : Prop :=
  groundUltraTree Ω w L U v V ∧ isSubset V T ∧
    ∀ i j, belongs i w → isSuccessor i j → functionGraph v j Ω →
      embeds Y j ∧ groundPureRow R T0 B W i V Y

def groundEdgeChoiceF (Ω w L U R T0 T B W v V Y : Fin n) : Code n :=
  let z (i : Fin n) := i.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let j := Fin.last (n+1)
  groundUltraTreeF Ω w L U v V ⊓ (isSubsetF V T ⊓
    (allQ <| allQ <| impQ (belongsF i (z w)) <| impQ (isSuccessorF i j) <|
      impQ (functionGraphF (z v) j (z Ω)) <| embedsF (z Y) j ⊓
        groundPureRowF (z R) (z T0) (z B) (z W) i (z V) (z Y)))

omit [M ⊨ ZFC.theory] in
theorem realize_groundEdgeChoice (Ω w L U R T0 T B W v V Y : Fin n)
    (e : Empty → M) (u : Fin n → M) :
    (groundEdgeChoiceF Ω w L U R T0 T B W v V Y).Realize e u ↔
      groundEdgeChoice (u Ω) (u w) (u L) (u U) (u R) (u T0) (u T) (u B) (u W) (u v) (u V) (u Y) := by
  simp only [groundEdgeChoiceF,groundEdgeChoice,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_groundUltraTree,
    realize_isSubset,realize_belongs,realize_isSuccessor,realize_functionGraph,
    realize_embeds,realize_groundPureRow,Fin.snoc_last,Fin.snoc_castSucc]

structure groundEdgePlan (Ω w L U R T0 B W Q T F J : M) : Prop where
  sub : isSubset Q T
  subtrees : functionOn F T
  values : functionOn J T
  choices : ∀ v V Y, graphAt F v V → graphAt J v Y → groundEdgeChoice Ω w L U R T0 T B W v V Y
  respects : ∀ u, belongs u Q → groundTreeRespects T F u

def groundEdgePlanF (Ω w L U R T0 B W Q T F J : Fin n) : Code n :=
  let z (i : Fin n) := i.castSucc.castSucc.castSucc
  let v := (Fin.last n).castSucc.castSucc
  let V := (Fin.last (n+1)).castSucc
  let Y := Fin.last (n+2)
  isSubsetF Q T ⊓ (functionOnF F T ⊓ (functionOnF J T ⊓
    ((allQ <| allQ <| allQ <| impQ (graphAtF (z F) v V) <| impQ (graphAtF (z J) v Y) <|
      groundEdgeChoiceF (z Ω) (z w) (z L) (z U) (z R) (z T0) (z T) (z B) (z W) v V Y) ⊓
    (allQ <| impQ (belongsF (Fin.last n) Q.castSucc) <|
      groundTreeRespectsF T.castSucc F.castSucc (Fin.last n)))))

omit [M ⊨ ZFC.theory] in
theorem realize_groundEdgePlan (Ω w L U R T0 B W Q T F J : Fin n)
    (e : Empty → M) (u : Fin n → M) :
    (groundEdgePlanF Ω w L U R T0 B W Q T F J).Realize e u ↔
      groundEdgePlan (u Ω) (u w) (u L) (u U) (u R) (u T0) (u B) (u W) (u Q) (u T) (u F) (u J) := by
  simp only [groundEdgePlanF,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_isSubset,realize_functionOn,realize_graphAt,
    realize_belongs,realize_groundEdgeChoice,realize_groundTreeRespects,Fin.snoc_last,Fin.snoc_castSucc]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun h => ⟨h.sub,h.subtrees,h.values,h.choices,h.respects⟩⟩

theorem groundEdgePlan.trees (h : groundEdgePlan Ω w L U R T0 B W Q T F J) :
    ∀ v V, graphAt F v V → groundUltraTree Ω w L U v V ∧ isSubset V T := by
  intro v V hv
  obtain ⟨Y,hY,_⟩ := h.values.entry (h.subtrees.domain hv)
  exact ⟨(h.choices v V Y hv hY).1,(h.choices v V Y hv hY).2.1⟩

theorem groundUltraTree.edge_plan (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hu : ultrafilterOn Ω U) (hp : groundUltraTrees Ω w L U P)
    (hr : groundInclusionOrder P R) (ho : preorderOn P R)
    (hTT0 : graphAt R T T0)
    (hD : groundDecisionTable R T0 w B W)
    (hwidth : ∀ i j q Y, belongs i w → isSuccessor i j → groundDecision R T0 B W i q Y → embeds Y j)
    (hsub : ∀ i e m A q Y r, belongs i w → groundDecision R T0 B W i q Y →
      groundUltraTree Ω w L U r q → graphAt r i e → pairCode e m A → isSubset Y A)
    (hΩ : groundUltraEntries w Ω) :
    ∃ Q F J, groundUltraTree Ω w L U s Q ∧ groundEdgePlan Ω w L U R T0 B W Q T F J := by
  let φ : Code 11 := exQ <| exQ <| pairCodeF 10 11 12 ⊓
    groundEdgeChoiceF 0 1 2 3 4 5 6 7 8 9 11 12
  have hv (v p : M) : φ.Realize default (Fin.snoc (Fin.snoc ![Ω,w,L,U,R,T0,T,B,W] v) p) ↔
      ∃ V Y, pairCode p V Y ∧ groundEdgeChoice Ω w L U R T0 T B W v V Y := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_pairCode,
      realize_groundEdgeChoice]
    rfl
  obtain ⟨A,hA,hAp⟩ := ground_uniformize T φ ![Ω,w,L,U,R,T0,T,B,W] (by
    intro v hvT
    apply Exists.imp (fun p h => (hv _ _).mpr h)
    by_cases hh : ∃ i j, belongs i w ∧ isSuccessor i j ∧ functionGraph v j Ω
    · obtain ⟨i,j,hi,hij,hvj⟩ := hh
      obtain ⟨e,_,he,_⟩ := hvj.2 i ((hij i).mpr (.inr rfl))
      obtain ⟨V,Y,hV,hVT,hY,hpure⟩ := hT.edge_decide hw hu hp hr ho hTT0 hD hwidth hsub hΩ hvT hi hij he
      obtain ⟨p,hp⟩ := pairCode_exists V Y
      refine ⟨p,V,Y,hp,hV,hVT,?_⟩
      intro i' j' hi' hij' hvj'
      obtain rfl := hvj.domain_unique hvj'
      obtain rfl := hij.injective (hw.member_ordinal hi) (hw.member_ordinal hi') hij'
      exact ⟨hY,hpure⟩
    · obtain ⟨V,hV,hVT,_⟩ := hT.prune hvT
      obtain ⟨Y,_,_⟩ := hw.1.1
      obtain ⟨p,hp⟩ := pairCode_exists V Y
      exact ⟨p,V,Y,hp,hV,hVT,fun i j hi hj hvi => (hh ⟨i,j,hi,hj,hvi⟩).elim⟩)
  simp only [hv] at hAp
  let φ₁ : Code 3 := exQ <| graphAtF 0 1 3 ⊓ exQ (pairCodeF 3 2 4)
  let φ₂ : Code 3 := exQ <| graphAtF 0 1 3 ⊓ exQ (pairCodeF 3 4 2)
  have hv₁ (v V : M) : φ₁.Realize default (Fin.snoc (Fin.snoc ![A] v) V) ↔
      ∃ p, graphAt A v p ∧ ∃ Y, pairCode p V Y := by
    simp only [φ₁,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_pairCode]
    rfl
  have hv₂ (v Y : M) : φ₂.Realize default (Fin.snoc (Fin.snoc ![A] v) Y) ↔
      ∃ p, graphAt A v p ∧ ∃ V, pairCode p V Y := by
    simp only [φ₂,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,realize_pairCode]
    rfl
  obtain ⟨F,hF,hFp⟩ := ground_uniformize T φ₁ ![A] (by
    intro v hv'
    obtain ⟨p,hp',_⟩ := hA.entry hv'
    obtain ⟨V,Y,hpair,_⟩ := hAp v p hp'
    exact ⟨V,(hv₁ _ _).mpr ⟨p,hp',Y,hpair⟩⟩)
  obtain ⟨J,hJ,hJp⟩ := ground_uniformize T φ₂ ![A] (by
    intro v hv'
    obtain ⟨p,hp',_⟩ := hA.entry hv'
    obtain ⟨V,Y,hpair,_⟩ := hAp v p hp'
    exact ⟨Y,(hv₂ _ _).mpr ⟨p,hp',V,hpair⟩⟩)
  simp only [hv₁] at hFp
  simp only [hv₂] at hJp
  have hchoose : ∀ v V Y, graphAt F v V → graphAt J v Y → groundEdgeChoice Ω w L U R T0 T B W v V Y := by
    intro v V Y hvF hvJ
    obtain ⟨p,hp,Y',hpY'⟩ := hFp v V hvF
    obtain ⟨q,hq,V',hqV'⟩ := hJp v Y hvJ
    obtain rfl := hA.single hp hq
    obtain ⟨_,rfl⟩ := hpY'.inj hqV'
    obtain ⟨V'',Y'',hpair,h⟩ := hAp v p hp
    obtain ⟨rfl,rfl⟩ := hpY'.inj hpair
    exact h
  obtain ⟨Q,hQ,hQT,hres⟩ := hT.fuse_ancestors hw hu hF (by
    intro v V hvF
    obtain ⟨Y,hY,_⟩ := hJ.entry (hF.domain hvF)
    exact ⟨(hchoose v V Y hvF hY).1,(hchoose v V Y hvF hY).2.1⟩)
  exact ⟨Q,F,J,hQ,⟨hQT,hF,hJ,hchoose,hres⟩⟩

end Michael.Internal
