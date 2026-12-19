module

public import Michael.Forcing.GroundRelativeLaverPredensityRowHull

/-!
# From a projected row decision to an in-hull label

Assume a condition extending the current label decides a permitted value,
compatibly with the current prefix. Neither this condition nor its prefix
need be in U. The master and the test for just this value produce a
label in D ∩ U, still compatible with the prefix. The original tag is
recorded separately, not imposed on the projection of the in-hull label.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {V D X n H : M}

def groundRowPossible (R S L π V p b B W n U H : M) : Prop :=
  ∀ a x, graphAt R a p → graphAt V a x →
    ∃ t c v, belongs t S ∧ graphAt L t x ∧ graphAt π t c ∧ groundCompatible R a c ∧
      belongs v U ∧ belongs v H ∧ groundDecision L b B W n t v

theorem groundRowPossible.reflect (h : groundRowPossible R S L π V p b B W n U H)
    (ho : preorderOn P R) (hl : preorderOn S L) (hπ : GroundProjection π S L P R)
    (hc : groundThreadClosed P R S L π U) (hr : groundRowHull S L b B W U)
    (hm : groundMasterOn P R U p) (hd : groundDense S L D)
    (hdu : belongs D U) (hnu : belongs n U)
    {a x : M} (hap : graphAt R a p) (hax : graphAt V a x) (hxu : belongs x U) :
    ∃ d y c v, graphAt R d a ∧ belongs y D ∧ belongs y U ∧ graphAt L y x ∧
      graphAt π y c ∧ graphAt R d c ∧ belongs v H ∧ groundRowBelow L b B W n y v := by
  obtain ⟨t,c,v,_,htx,htc,⟨d,hda,hdc⟩,hvu,hv,htv⟩ := h a x hap hax
  obtain ⟨Y,hyu,hY⟩ := hr D hdu hd.1 n hnu v hvu x hxu
  have hys : isSubset Y S := fun y hy => hd.1 y ((hY y).mp hy).1
  obtain ⟨F,_,hf⟩ := (hc Y hyu hys).2
  obtain ⟨r,hrt,hrd⟩ := hπ.lift htc hdc
  obtain ⟨z,hz,hzr⟩ := hd.2 r (hl.2.1 _ _ hrt).1
  have hzt := hl.2.2 _ _ _ hzr hrt
  have hzy : belongs z Y := (hY z).mpr ⟨hz,hl.2.2 _ _ _ hzt htx,t,hzt,htv⟩
  obtain ⟨e,he,hze,_⟩ := hπ.graph.2 z (hd.1 z hz)
  have hea := ho.2.2 _ _ _ (hπ.mono hze hrd hzr) hda
  obtain ⟨u,y,hua,huy⟩ := hf.1.2.2.2.2 a z e hzy hze ⟨e,hea,ho.1 e he⟩
  obtain ⟨k,hyk,huk⟩ := hf.1.2.1 u y huy
  obtain ⟨hyd,hyx,hyv⟩ := (hY y).mp (hf.1.entry huy).2
  exact ⟨u,y,k,v,hua,hyd,hf.2.1 p hm u y (ho.2.2 _ _ _ hua hap) huy,hyx,hyk,huk,hv,hyv⟩

theorem groundRowPossible.request (h : groundRowPossible R S L π V p b B W n U H)
    (ho : preorderOn P R) (hl : preorderOn S L) (hπ : GroundProjection π S L P R)
    (hc : groundThreadClosed P R S L π U) (hr : groundRowHull S L b B W U)
    (hm : groundMasterOn P R U p) (hd : groundDense S L D)
    (hdu : belongs D U) (hnu : belongs n U)
    (ht : groundThread P R π X V) (hpre : groundProjectedPredense R π X p)
    (hu : ∀ a x, graphAt R a p → graphAt V a x → belongs x U) :
    ∃ F, groundLocalRequest R S π U p F ∧
      (∀ a y, graphAt F a y → belongs y D ∧ ∃ v, belongs v H ∧ groundRowBelow L b B W n y v) ∧
      ∀ a y, graphAt F a y → ∃ x, graphAt V a x ∧ graphAt L y x := by
  obtain ⟨F,hF⟩ := groundLocalRequest.relation P D
    (belongsF 11 0 ⊓ (exQ (graphAtF 1 10 12 ⊓ graphAtF 2 11 12) ⊓
      (exQ (graphAtF 3 11 12 ⊓ graphAtF 4 10 12) ⊓
        exQ (belongsF 12 5 ⊓ groundRowBelowF 2 6 7 8 9 11 12)))) ![U,V,L,π,R,H,b,B,W,n]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt,
    realize_belongs,realize_groundRowBelow] at hF
  have hf : ∀ a y, graphAt F a y ↔ belongs a P ∧ belongs y D ∧ belongs y U ∧
      (∃ x, graphAt V a x ∧ graphAt L y x) ∧ (∃ c, graphAt π y c ∧ graphAt R a c) ∧
      ∃ v, belongs v H ∧ groundRowBelow L b B W n y v := hF
  refine ⟨F,⟨?_,?_⟩,?_,?_⟩
  · intro a y hay
    obtain ⟨_,hy,hyu,_,he,_⟩ := (hf a y).mp hay
    exact ⟨hyu,hd.1 y hy,he⟩
  · intro a hap
    obtain ⟨d,x,hda,hdx⟩ := ht.decides hpre hap
    have hdp := ho.2.2 _ _ _ hda hap
    obtain ⟨u,y,c,v,hud,hyd,hyu,hyx,hyc,huc,hv,hyv⟩ :=
      h.reflect ho hl hπ hc hr hm hd hdu hnu hdp hdx (hu d x hdp hdx)
    exact ⟨u,y,ho.2.2 _ _ _ hud hda,(hf u y).mpr
      ⟨(ho.2.1 _ _ hud).1,hyd,hyu,⟨x,ht.2.2.1 _ _ _ hdx hud,hyx⟩,⟨c,hyc,huc⟩,v,hv,hyv⟩⟩
  · intro a y hay
    obtain ⟨_,hy,_,_,_,hv⟩ := (hf a y).mp hay
    exact ⟨hy,hv⟩
  · exact fun a y hay => ((hf a y).mp hay).2.2.2.1

end Michael.Internal
