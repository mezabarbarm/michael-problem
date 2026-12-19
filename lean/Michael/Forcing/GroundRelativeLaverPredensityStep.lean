module

public import Michael.Forcing.GroundRelativeLaverPredensityRow
public import Michael.Forcing.GroundRelativeLaverLocalLink

/-!
# One simultaneous row and dense-set step

The hypothesis concerns ordinary decisions in the full forcing, with a
compatible prefix. No dense thinning inside U and no persistent selector
for the next row are required in the input. The tag is essential: replacing
the tagged request by the union of all its values may break the link.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {V D X n H T C γ i j σ τ : M}

omit [M ⊨ ZFC.theory] in
theorem groundRowBelow.compatible {y v r z : M} (h : groundRowBelow L b B W n y v)
    (hl : preorderOn S L) (hrow : groundDecisionRow L b B W n)
    (hr : groundDecision L b B W n r z) (hrc : groundCompatible L r y) : z = v := by
  obtain ⟨t,hyt,htv⟩ := h
  obtain ⟨u,hur,huy⟩ := hrc
  exact hrow.1 r z t v hr htv ⟨u,hur,hl.2.2 _ _ _ huy hyt⟩

theorem groundRowPossible.advance (h : groundRowPossible R S L π V p b B W n U H)
    (ho : preorderOn P R) (hl : preorderOn S L) (hz : preorderOn Q Z)
    (hS : groundLayer T C w γ S L) (hQ : groundLayer T C w j Q Z)
    (hπ : groundHistoryProjection π S P i) (hσ : groundHistoryProjection σ S Q j)
    (hτ : groundHistoryProjection τ Q P i)
    (hπ' : GroundProjection π S L P R) (hσ' : GroundProjection σ S L Q Z)
    (hτ' : GroundProjection τ Q Z P R)
    (hadv : groundLocalAdvance P R Q Z τ U)
    (hc : groundThreadClosed P R S L π U) (hr : groundRowHull S L b B W U)
    (hp : belongs p P) (hm : groundMasterOn P R U p) (hd : groundDense S L D)
    (hdu : belongs D U) (hnu : belongs n U) (hrow : groundDecisionRow L b B W n)
    (ht : groundThread P R π X V) (hpre : groundProjectedPredense R π X p)
    (hu : ∀ a x, graphAt R a p → graphAt V a x → belongs x U)
    (huσ : ∀ x y, belongs x U → graphAt σ x y → belongs y U) :
    ∃ q V', groundLaverLocalStage T C w U S L j q V' ∧ groundRestriction p q i ∧
      (groundSupported p U → (∀ d, belongs d j → ¬belongs d i → belongs d U) →
        groundSupported q U) ∧
      (∀ a y, graphAt V' a y → belongs y D ∧ belongs y U ∧ graphAt L y b ∧
        (∃ v, belongs v H ∧ groundRowBelow L b B W n y v) ∧
          ∀ r z, groundDecision L b B W n r z → groundCompatible L r y → belongs z H) ∧
      ∀ I A, functionOn A I → graphAt A i V → graphAt A j V' →
        groundLaverLimitLink T S L A i j q := by
  obtain ⟨F,hf,hgood,hstep⟩ := h.request ho hl hπ' hc hr hm hd hdu hnu ht hpre hu
  have hcomm : ∀ x y a, graphAt σ x y → graphAt π x a → graphAt τ y a := by
    intro x y a hxy hxa
    have hx := (show functionOn σ S from ⟨Q,hσ.1⟩).domain hxy
    obtain ⟨e,_,hye,_⟩ := hτ.1.2 y (hσ.1.value hx hxy)
    obtain rfl := hπ.1.single hx hxa (hπ.compose_at hS.1 hσ hτ hxy hye)
    exact hye
  obtain ⟨q,Y,V',hqp,hq,hys,hyu,hpre',ht',hrange,hcone⟩ :=
    hadv.transport ho hz hτ' hσ' hcomm huσ hp hm hf
  have hqQ := (show functionOn τ Q from ⟨P,hτ.1⟩).domain hqp
  have hrest := hτ.2 q p hqp
  refine ⟨q,V',⟨Q,Z,σ,Y,hQ,hσ,hqQ,hq,hys,hpre',ht',
      fun _ _ _ e => hyu _ (ht'.entry e).2⟩,hrest,
      hrest.supported_of_gap ((hQ.1 q).mp hqQ).1.1,?_,?_⟩
  · intro a y hay
    have hy := (ht'.entry hay).2
    obtain ⟨c,hcy⟩ := hrange y hy
    obtain ⟨hyd,v,hv,hyv⟩ := hgood c y hcy
    obtain ⟨t,hyt,htv⟩ := hyv
    refine ⟨hyd,hyu _ hy,hl.2.2 _ _ _ hyt htv.1,⟨v,hv,t,hyt,htv⟩,?_⟩
    intro r z hrz hcomp
    have hzv := groundRowBelow.compatible (y := y) (v := v) ⟨t,hyt,htv⟩ hl hrow hrz hcomp
    exact hzv.symm ▸ hv
  · intro I A hA hv hv'
    apply groundLaverLocalStage.limit_link hS hQ hτ hqQ hA hv hv'
    intro d y a hdq hdy hda
    obtain ⟨c,hac,hcy⟩ := hcone d y a hdq hdy hda
    obtain ⟨x,hcx,hyx⟩ := hstep c y hcy
    exact ⟨x,ht.2.2.1 c x a hcx hac,hyx⟩

end Michael.Internal
