module

public import Michael.Forcing.GroundOpEnumeration
public import Michael.Forcing.GroundFunctionDecisions
public import Michael.Forcing.GroundFinitePreservation
public import Michael.Forcing.GroundBitValues

/-!
# Reflecting a new operation to old parameters below a master

The decisions of one name for a function are read by the old master.
Use the same argument on all finite tuples and all internal naturals
to reflect an operation with countable rows.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b w X T D A W B : M}

theorem groundClosedSets.members (hw : omegaSet w) (hc : embeds X w) (hx : isSubset X A) :
    groundClosedSets w A (fun U => isSubset X U) := by
  obtain ⟨F,hf,he⟩ := groundOpSmall.of_formula hw A (belongsF 2 0) ![X]
    (fun _ y => belongs y X) (fun _ _ => realize_belongs _ _ _ _)
    (fun _ _ => ⟨X,hc,fun _ hy => ⟨hx _ hy,hy⟩⟩)
  refine ⟨F,hf,fun U hu _ ho x h => ?_⟩
  obtain ⟨a,ha,he'⟩ := hw.1.1
  have ht : groundFiniteSequence a U w := ⟨a,ha,fun i hi => (he' i hi).elim,
    fun i hi => (he' i hi).elim⟩
  exact ho a ht x ((he a (ht.widen hu) x).mpr h)

theorem groundClosedSets.tuples (hw : omegaSet w) (A : M) :
    groundClosedSets w A (fun U => ∀ t, belongs t A → groundFiniteSequence t U w → belongs t U) := by
  obtain ⟨F,hf,he⟩ := groundOpSmall.of_formula hw A (belongsF 2 0 ⊓ sameF 2 1) ![A]
    (fun t y => belongs y A ∧ y = t)
    (by intro _ _; simp only [BoundedFormula.realize_inf,realize_belongs,realize_same]; rfl)
    (by
      intro t _
      obtain ⟨z,hz,_⟩ := hw.1.1
      obtain ⟨Y,hY⟩ := doubleton_exists t t
      have hy := singleton_iff.mpr hY
      refine ⟨Y,hw.indexSize.adjoin (x := t) (embeds.subset (hw.transitive _ hz))
        (fun _ h => .inr ((hy _).mp h)),?_⟩
      exact fun y h => ⟨h.1,(hy _).mpr h.2⟩)
  exact ⟨F,hf,fun U hu _ ho t hta ht => ho t ht t ((he t (ht.widen hu) t).mpr ⟨hta,rfl⟩)⟩

theorem groundClosedSets.decisions (hw : omegaSet w) (ha : groundParameters P R A)
    (ho : forcingOrder P R b) (hx : isSubset X A) (ht : groundDecisionTable R b D X W) :
    groundClosedSets w A (fun U => ∀ q, groundMasterOn P R U q →
      ∀ a, belongs a D → belongs a U → ∀ r, graphAt R r q → ∀ y,
        groundDecision R b X W a r y → belongs y U) := by
  have h₁ := groundClosedSets.binary hw A (groundDecisionTestF 0 1 2 3 4 5 7) ![P,R,b,X,W]
    (fun a _ E => groundDecisionTest P R b X W a E)
    (fun _ _ _ => realize_groundDecisionTest _ _ _ _ _ _ _ _ _)
    (fun _ _ _ _ e f => extensionality fun x => (e x).trans (f x).symm)
  have h₂ := groundClosedSets.choose hw A (groundDecisionF 0 1 2 3 4 5 6) ![R,b,X,W]
    (groundDecision R b X W) (fun _ _ _ => realize_groundDecision _ _ _ _ _ _ _ _ _)
  apply (h₁.and hw h₂).imp
  rintro U _ _ ⟨h₁,h₂⟩ q hm a hd hu r hr y hy
  obtain ⟨E,he,_⟩ := ground_decision_test P R b X W a
  have hden := he.dense ho.preorder (ht _ hd)
  have hE := h₁ a hu a hu E (ha.2 E hden) he
  obtain ⟨d,hdu,hde,hc⟩ := hm E hE hden r hr
  have hdP := hden.1 _ hde
  have hdb : groundCompatible R d b := ⟨d,ho.1 d hdP,ho.2.2.2.2 d hdP⟩
  obtain ⟨z,hz⟩ := ((he d).mp hde).2.resolve_left (fun h => h hdb)
  obtain ⟨z',hz'U,hz'⟩ := h₂ a hu d hdu ⟨z,hx _ hz.2.1,hz⟩
  exact ((ht _ hd).1 _ _ _ _ hy hz' hc).symm ▸ hz'U

variable [Countable M]

theorem groundClosedSets.function_values (hw : omegaSet w) (ha : groundParameters P R A)
    (ho : forcingOrder P R b) (hx : isSubset X A) {f : GroundName P}
    (hf : ho.forcesFunction b f D X) :
    groundClosedSets w A (fun U => ∀ q, groundMasterOn P R U q →
      ∀ (G : Set M) (hg : GroundGeneric P R G), q ∈ G →
        ∀ a, belongs a D → belongs a U → ∀ y,
          graphAt (hg.interpret ho.preorder f) (hg.embed ho a) y →
          belongs y (hg.embed ho U)) := by
  obtain ⟨W,hW,he⟩ := hf.table
  apply (groundClosedSets.decisions hw ha ho hx hW).imp
  intro U _ _ hc q hm G hg hq a hd hu y hy
  have hfun := (hg.function_iff ho f D X).mpr ⟨b,hg.top_mem ho,hf⟩
  have hyX := hfun.value ((hg.embed_mem ho a D).mpr hd) hy
  obtain ⟨z,hz,rfl⟩ := (hg.belongs_embed_iff ho y X).mp hyX
  obtain ⟨p,hp,hev⟩ := (hg.value_iff ho f a z).mp hy
  obtain ⟨r,hr,hrq,hrp⟩ := hg.directed hq hp
  have hrP := hg.domain hr
  apply (hg.embed_mem ho z U).mpr
  refine hc q hm a hd hu r hrq z ⟨ho.2.2.2.2 _ hrP,hz,(he r hrP a hd z hz).mpr ?_⟩
  exact groundForces.strengthen (φ := graphAtF (0 : Fin 3) 1 2)
    (v := ![f.val,(ho.check a).val,(ho.check z).val]) hev ho.preorder hrp

theorem groundClosedSets.op_lift_aux (hw : omegaSet w) (ha : groundParameters P R A)
    (ho : forcingOrder P R b) (hx : isSubset X A) (h0 : ∃ x, belongs x X)
    (ht : groundSequences T X w) (hd : groundProduct D T w)
    (hTA : isSubset T A) (hDA : isSubset D A) (hwA : isSubset w A)
    (F : GroundName P)
    (hF : ∀ (G : Set M) (hg : GroundGeneric P R G), groundOpSmall (hg.embed ho w)
      (hg.embed ho X) (hg.interpret ho.preorder F)) :
    groundClosedSets w A (fun U => ∀ q, groundMasterOn P R U q →
      ∀ (G : Set M) (hg : GroundGeneric P R G), q ∈ G → ∀ V, intersectionSet V U X →
        groundOpClosed (hg.embed ho w) (hg.interpret ho.preorder F) (hg.embed ho V)) := by
  obtain ⟨x,hxX⟩ := h0
  obtain ⟨f,hf⟩ := groundMaximum_generics ho.preorder ho.2.2.2.1
    (groundOpEnumerationF 0 1 2 3) ![ho.check D,ho.check X,F] (by
      intro G hg _
      let _ := hg.zfc ho
      simp only [realize_groundOpEnumeration]
      exact (hF G hg).enumerate ((hg.embed_mem ho x X).mpr hxX)
        (hg.embed_sequences ho hw ht) (hg.embed_product ho hd))
  have hf' (G : Set M) (hg : GroundGeneric P R G) :
      groundOpEnumeration (hg.embed ho D) (hg.embed ho X)
        (hg.interpret ho.preorder F) (hg.interpret ho.preorder f) :=
    (realize_groundOpEnumeration _ _ _ _ _ _).mp (hf G hg (hg.top_mem ho))
  have hforced : ho.forcesFunction b f D X := by
    let v : Fin 3 → GroundName P := ![f,ho.check D,ho.check X]
    have he : Subtype.val ∘ v = ![f.val,(ho.check D).val,(ho.check X).val] := by
      funext i
      fin_cases i <;> rfl
    unfold forcingOrder.forcesFunction
    rw [← he]
    apply (groundForces_iff_generics ho.preorder ho.2.2.2.1 _ v).mpr
    intro G hg _
    exact (realize_functionGraph _ _ _ _ _).mpr (hf' _ hg).1
  have h := (groundClosedSets.function_values hw ha ho hx hforced).and hw
    ((groundClosedSets.members hw (embeds.refl w) hwA).and hw
      ((groundClosedSets.tuples hw A).and hw (groundClosedSets.pair hw A)))
  apply h.imp
  rintro U _ _ ⟨hv,hwu,htu,hpu⟩ q hm G hg hq V hV
  let _ := hg.zfc ho
  have hVX : isSubset V X := fun _ h => ((hV _).mp h).2
  have hVU : isSubset V U := fun _ h => ((hV _).mp h).1
  have ht' := hg.embed_sequences ho hw ht
  have hd' := hg.embed_product ho hd
  apply (hf' _ hg).closed (hg.embed_omega ho hw) ht' hd' ((hg.embed_subset ho V X).mpr hVX)
  intro t htv i hi a y hpair hay
  obtain ⟨B,hB,_⟩ := ground_sequences V hw
  have hB' := hg.embed_sequences ho hw hB
  obtain ⟨u,hu,rfl⟩ := (hg.belongs_embed_iff ho t B).mp ((hB' _).mpr htv)
  obtain ⟨j,hj,rfl⟩ := (hg.belongs_embed_iff ho i w).mp hi
  have hu' := (hB _).mp hu
  have huT := (ht _).mpr (hu'.widen hVX)
  obtain ⟨d,hd'⟩ := pairCode_exists u j
  obtain rfl := hpair.unique ((hg.embed_pair ho d u j).mpr hd')
  have hdD := (hd d).mpr ⟨u,huT,j,hj,hd'⟩
  have hdU := hpu u (htu _ (hTA _ huT) (hu'.widen hVU)) j (hwu _ hj) d (hDA _ hdD) hd'
  have hyU := hv q hm G hg hq d hdD hdU y hay
  have hyX := (hf' _ hg).1.value ((hg.embed_mem ho d D).mpr hdD) hay
  obtain ⟨z,hz,rfl⟩ := (hg.belongs_embed_iff ho y U).mp hyU
  exact (hg.embed_mem ho z V).mpr ((hV z).mpr ⟨hz,(hg.embed_mem ho z X).mp hyX⟩)

omit [Countable M] [M ⊨ ZFC.theory] in
theorem groundMasterOn.of_intersection {U V q : M}
    (hm : groundMasterOn P R U q) (ha : groundParameters P R A) (hu : intersectionSet U V A) :
    groundMasterOn P R V q := by
  intro D hd hd' r hr
  obtain ⟨d,hdU,hdD,hc⟩ := hm D ((hu D).mpr ⟨hd,ha.2 _ hd'⟩) hd' r hr
  exact ⟨d,((hu d).mp hdU).1,hdD,hc⟩

theorem groundClosedSets.op_lift (hw : omegaSet w) (ha : groundParameters P R A)
    (ho : forcingOrder P R b) (hx : isSubset X A) (h0 : ∃ x, belongs x X)
    (F : GroundName P)
    (hF : ∀ (G : Set M) (hg : GroundGeneric P R G), groundOpSmall (hg.embed ho w)
      (hg.embed ho X) (hg.interpret ho.preorder F)) :
    groundClosedSets w A (fun U => ∀ q, groundMasterOn P R U q →
      ∀ (G : Set M) (hg : GroundGeneric P R G), q ∈ G → ∀ V, intersectionSet V U X →
        groundOpClosed (hg.embed ho w) (hg.interpret ho.preorder F) (hg.embed ho V)) := by
  obtain ⟨T,ht,_⟩ := ground_sequences X hw
  obtain ⟨D,hd,_⟩ := ground_product T w
  obtain ⟨B,hb⟩ := ground_union₂ T D
  obtain ⟨C,hc⟩ := ground_union₂ w A
  obtain ⟨E,he⟩ := ground_union₂ B C
  have hAE : isSubset A E := fun _ h => (he _).mpr (.inr ((hc _).mpr (.inr h)))
  have hPE : groundParameters P R E :=
    ⟨fun _ h => hAE _ (ha.1 _ h),fun _ h => hAE _ (ha.2 _ h)⟩
  have h := groundClosedSets.op_lift_aux hw hPE ho (fun _ h => hAE _ (hx _ h)) h0 ht hd
    (fun _ h => (he _).mpr (.inl ((hb _).mpr (.inl h))))
    (fun _ h => (he _).mpr (.inl ((hb _).mpr (.inr h))))
    (fun _ h => (he _).mpr (.inr ((hc _).mpr (.inl h)))) F hF
  apply (h.project hw hAE).imp
  rintro U _ _ ⟨Y,_,_,hc,hu⟩ q hm G hg hq V hv
  apply hc q (hm.of_intersection ha hu) _ hg hq V
  intro x
  rw [hv,hu]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hx _ h.2⟩,h.2⟩⟩

end Michael.Internal
