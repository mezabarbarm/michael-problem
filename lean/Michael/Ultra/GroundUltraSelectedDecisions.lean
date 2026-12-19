module

public import Michael.Ultra.GroundUltraSelectedRules
public import Michael.Ultra.GroundUltraSelectedRange

/-! # Reading a finite selector by an internal ground decision table

A generic meeting the forcing condition deciding the rules can always
be taken through a prescribed decision. The rules therefore bound every
entry of the table, not just the ones seen by the original generic.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {w Ω L U P R t : M} {G : Set M}

theorem GroundGeneric.ultra_decisions (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    {z E H D : hg.Extension ho.preorder} (hz : hg.ultraBranch ho w Ω L U z)
    (hc : groundUltraChain (hg.embed ho w) z E H) (hD : functionOn D (hg.embed ho w))
    (hsub : ∀ i V A, graphAt D i V → graphAt E i A → isSubset V A)
    (hwidth : ∀ i V j, graphAt D i V → isSuccessor i j → embeds V j) :
    ∃ T B W, T ∈ G ∧ groundDecisionTable R T w B W ∧
      (∀ i j q Y, belongs i w → isSuccessor i j → groundDecision R T B W i q Y → embeds Y j) ∧
      (∀ i e m A q Y v, belongs i w → groundDecision R T B W i q Y →
        groundUltraTree Ω w L U v q → graphAt v i e → pairCode e m A → isSubset Y A) ∧
      (∀ i q Y, belongs i w → q ∈ G → groundDecision R T B W i q Y →
        graphAt D (hg.embed ho i) (hg.embed ho Y)) := by
  let _ := hg.zfc ho
  obtain ⟨B,hB,hfin⟩ := hg.ultraSelected_range ho hw h hz hc hD hsub
  obtain ⟨f,rfl⟩ := hg.interpret_surjective ho.preorder D
  have hp := h.2.2.2.2.2.1
  obtain ⟨S,hS,hst⟩ := ground_uniformize P (groundUltraTreeF 0 1 2 3 5 4) ![Ω,w,L,U] (by
    intro T ht
    obtain ⟨s,hs⟩ := (hp T).mp ht
    exact ⟨s,(realize_groundUltraTree _ _ _ _ _ _ _ _).mpr hs⟩)
  simp only [realize_groundUltraTree] at hst
  obtain ⟨J,hJ⟩ := ho.filter_name
  have hr := hz.selected_rules hc hD hsub hwidth (S:=S) (J:=J) hst (hJ G hg)
  obtain ⟨p,hpG,hpF⟩ := (hg.function_iff ho f w B).mp hB
  obtain ⟨r,hrG,hrF⟩ := (hg.selected_rules_iff ho f J S).mp hr
  obtain ⟨T,hTG,hTp,hTr⟩ := hg.directed hpG hrG
  have hT : ho.forcesFunction T f w B :=
    groundForces.strengthen (φ:=functionGraphF (0 : Fin 3) 1 2)
      (v:=![f.val,(ho.check w).val,(ho.check B).val]) hpF ho.preorder hTp
  obtain ⟨W,ht,he⟩ := hT.table
  have read {G' : Set M} (g : GroundGeneric P R G') {q i Y : M} (hq : q ∈ G')
      (hi : belongs i w) (hy : groundDecision R T B W i q Y) :
      graphAt (g.interpret ho.preorder f) (g.embed ho i) (g.embed ho Y) :=
    (g.value_iff ho f i Y).mpr ⟨q,hq,(he q (g.domain hq) i hi Y hy.2.1).mp hy.2.2⟩
  have rules {G' : Set M} (g : GroundGeneric P R G') {q i Y : M} (hq : q ∈ G')
      (hi : belongs i w) (hy : groundDecision R T B W i q Y) :=
    ((g.selected_rules_iff ho f J S).mpr ⟨r,g.upward (g.upward hq hy.1) hTr,hrF⟩)
      _ _ (read g hq hi hy)
  refine ⟨T,B,W,hTG,ht,?_,?_,fun _ _ _ hi hq hy => read hg hq hi hy⟩
  · intro i j q Y hi hs hy
    obtain ⟨G',hq,g⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hy.1).1
    obtain ⟨j',hj',hs'⟩ := hw.1.2 i hi
    obtain rfl := hs.unique hs'
    exact g.reflect_finite_embeds ho hw (hfin Y hy.2.1) ⟨_,hj',embeds.refl _⟩
      ((rules g hq hi hy).1 _ (g.embed_successor ho hs))
  · intro i e m A q Y v hi hy hv hve he'
    obtain ⟨G',hq,g⟩ := exists_groundGeneric ho.preorder (ho.2.1 _ _ hy.1).1
    obtain ⟨v',hsv,_⟩ := hS.entry (g.domain hq)
    obtain rfl := hv.stem_unique (hst q v' hsv)
    exact (g.embed_subset ho _ _).mp ((rules g hq hi hy).2 _
      ((g.embed_mem ho q P).mpr (g.domain hq)) ((hJ G' g q).mpr hq) _ _ _ _
      ((g.embed_graph ho S _ _).mpr hsv) ((g.embed_graph ho _ _ _).mpr hve)
      ((g.embed_pair ho _ _ _).mpr he'))

end Michael.Internal
