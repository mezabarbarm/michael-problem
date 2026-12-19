module

public import Michael.Ultra.GroundUltraGenericPlan
public import Michael.Ultra.GroundUltraMapPick
public import Michael.Ultra.GroundUltraGenericAncestors
public import Michael.Ultra.GroundUltraSelectedDecisions

/-! # The actual ultrafilter extension reads finite subsets by old selectors -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory] [Countable M]
variable {Ω U w L P R t : M} {G : Set M}

theorem GroundGeneric.ultra_selection (hg : GroundGeneric P R G) (ho : forcingOrder P R t)
    (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    {z E H : hg.Extension ho.preorder}
    (hz : hg.ultraBranch ho w Ω L U z) (hc : groundUltraChain (hg.embed ho w) z E H) :
    hg.ultraSelection ho w Ω z E := by
  let _ := hg.zfc ho
  intro D hD hsub hwidth
  obtain ⟨T0,B,W,hT0,htable,hbounded,hrow,hread⟩ :=
    hg.ultra_decisions ho hw h hz hc hD hsub hwidth
  obtain ⟨Q,T,F,J,hQ,hplan⟩ := hg.ultra_edge_plan hw h hT0 htable hbounded hrow
  obtain ⟨r,hr⟩ := (h.2.2.2.2.2.1 Q).mp (hg.domain hQ)
  obtain ⟨S,hS,hSfinite,hSiff⟩ := hr.map_pick hw hplan.values (by
    intro v Y i j hv hJ hi hij hvj
    obtain ⟨V,hV,_⟩ := hplan.subtrees.entry (hplan.sub v hv)
    exact ((hplan.choices v V Y hV hJ).2.2 i j hi hij hvj).1)
  refine ⟨Q,S,hQ,hS,hSfinite,?_⟩
  intro i e s A hi hie hs hSA V y hiV hy
  obtain ⟨v,U',hv,hnext,hvi,hsv,hF,hU'⟩ :=
    hg.ultra_ancestor_generic ho hw h hz hQ hplan.sub hplan.subtrees hplan.trees hplan.respects
      hi hie hs (hS.domain hSA)
  obtain ⟨Y,hY,_⟩ := hplan.values.entry (hplan.sub v hv)
  obtain ⟨i',j,hsi,hij,hvj,_,he⟩ := hnext
  have hsion : functionOn s i' := ⟨Ω,hsi⟩
  have eq : i' = i := by
    apply extensionality
    intro x
    exact ⟨fun hx => let ⟨y,hy,_⟩ := hsion.entry hx; hsv.1.domain hy,
      fun hx => let ⟨y,hy,_⟩ := hsv.1.entry hx; hsion.domain hy⟩
  subst i'
  have hpure := ((hplan.choices v U' Y hF hY).2.2 i j hi hij hvj).2
  obtain ⟨q,hq,hqY⟩ := hpure.meet hg ho.preorder hU'
  have hI := hread i q Y hi hq hqY
  obtain rfl := hD.single hiV hI
  exact (hSiff s A e y hSA).mpr ⟨v,Y,hv,⟨i,j,hsi,hij,hvj,hsv.2,he⟩,hY,
    (hg.embed_mem ho y Y).mp hy⟩

end Michael.Internal
