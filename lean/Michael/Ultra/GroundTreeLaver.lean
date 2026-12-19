module

public import Michael.Ultra.GroundTreeBudget

/-!
# The internal Laver property of the ultrafilter tree order

Choose the unavoidable value at every node for each row. These choices
are stable on many immediate successors, so thinning the successor colors
gives a slalom. The set of all nodes respecting this slalom keeps splitting.
Taking its prefix-closed core suffices, since the value of each deciding
condition agrees with the unavoidable value at its own stem.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω U w L P R T B W s t J h A V g f I F : M}

theorem groundUltraTree.thin_nodes (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hf : groundWidth w f) (hg : groundWidth w g)
    (hsq : ∀ i m a, graphAt f i m → graphAt g i a → ∀ Y, groundProduct Y a a → embeds Y m)
    (hv : functionOn V T) (hvec : ∀ t v, graphAt V t v → functionGraph v w w)
    (hI : injectiveGraph I T w) (hpos : ∀ t k, graphAt I t k → ¬ isEmptySet k)
    (hF : functionOn F T)
    (hedge : ∀ t k H, graphAt I t k → graphAt F t H → groundTreeEdges Ω U T V g t k H) :
    ∃ Q S, groundUltraTree Ω w L U s Q ∧ isSubset Q T ∧ groundSlalom w f S ∧
      ∀ t, belongs t Q → ∀ i d X, groundSequenceDigit V t i d → graphAt S i X → belongs d X := by
  let φ : Code 8 := exQ (exQ (graphAtF 0 6 8 ⊓ (graphAtF 1 6 9 ⊓
    groundTreeRoomF 2 3 4 5 6 9 8 7)))
  obtain ⟨S,hS,hS'⟩ := ground_uniformize w φ ![f,g,V,F,I,s] (by
    intro i hi
    obtain ⟨m,_,him,_⟩ := hf.1.2 i hi
    obtain ⟨a,_,hia,_⟩ := hg.1.2 i hi
    obtain ⟨X,hX⟩ := ground_tree_room hw hg hia (hsq i m a him hia) hv hvec hT.1 hI hpos hF hedge
    refine ⟨X,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundTreeRoom]
    exact ⟨m,a,him,hia,hX⟩)
  have room (i X : M) (hx : graphAt S i X) : ∃ m a, graphAt f i m ∧ graphAt g i a ∧
      groundTreeRoom V F I s i a m X := by
    have h := hS' i X hx
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundTreeRoom] at h
    exact h
  have hsl : groundSlalom w f S := by
    refine ⟨hS,fun i X hx m hm => ?_⟩
    obtain ⟨m',a,hm',_,hroom⟩ := room i X hx
    obtain rfl := hf.1.single (hS.domain hx) hm hm'
    exact hroom.1
  let ψ : Code 3 := allQ (allQ (allQ (impQ (groundSequenceDigitF 0 2 3 4)
    (impQ (graphAtF 1 3 5) (belongsF 4 5)))))
  obtain ⟨D,hD⟩ := ground_separate T ψ ![V,S]
  have hd (t : M) : belongs t D ↔ belongs t T ∧ ∀ i d X,
      groundSequenceDigit V t i d → graphAt S i X → belongs d X := by
    simp only [hD,ψ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      realize_groundSequenceDigit,realize_graphAt,realize_belongs]
    rfl
  have hsd : belongs s D := by
    refine (hd s).mpr ⟨hT.1,fun i d X hid hx => ?_⟩
    obtain ⟨_,_,_,_,hr⟩ := room i X hx
    exact hr.2.1 d hid
  have hsplit : groundSustained Ω U D := by
    intro t htd
    obtain ⟨ht,ht'⟩ := (hd t).mp htd
    obtain ⟨k,_,htk,_⟩ := hI.1.2 t ht
    obtain ⟨H,hth,_⟩ := hF.entry ht
    obtain ⟨hh,hs,hb⟩ := hedge t k H htk hth
    apply hs.mono
    intro u hu
    refine (hd u).mpr ⟨hh u hu,?_⟩
    intro i d X hid hx
    obtain ⟨_,a,_,hia,hroom⟩ := room i X hx
    have hocc : groundColorOccurs V H i d := ⟨u,hu,hid⟩
    by_cases hka : belongs k a
    · exact hroom.2.2 t k H htk hka hth d hocc
    obtain ⟨_,_,hocc'⟩ := hb i a hia
    exact ht' i d X ((hocc' d hocc).2 hka) hx
  obtain ⟨Q,hQ,hq⟩ := hT.core hw (fun t ht => ((hd t).mp ht).1) hsplit hsd
  exact ⟨Q,S,hQ,fun t ht => ((hd t).mp (hq _ ht)).1,hsl,
    fun t ht => ((hd t).mp (hq _ ht)).2⟩

theorem groundUltraTree.read_slalom (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hu : ultrafilterOn Ω U) (hcol : groundUltraColors Ω w U)
    (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R)
    (hd : groundDecisionTable R T w B W) (hJ : functionOn J A) (hh : functionGraph h w w)
    (hv : functionOn V T) (hvec : ∀ t v, graphAt V t v → groundTreeReading w Ω U R T B W J h t v)
    (ht : embeds T w) (hf : groundWidth w f) :
    ∃ Q S, groundUltraTree Ω w L U s Q ∧ isSubset Q T ∧ groundSlalom w f S ∧
      ∀ t, belongs t Q → ∀ i d X, groundSequenceDigit V t i d → graphAt S i X → belongs d X := by
  obtain ⟨I,hI,hpos⟩ := ht.positive hw
  obtain ⟨g,hg,hsq⟩ := groundWidth.sqrt hw hf
  let φ : Code 8 := exQ (graphAtF 0 6 8 ⊓ groundTreeEdgesF 1 2 3 4 5 6 8 7)
  obtain ⟨F,hF,hF'⟩ := ground_uniformize T φ ![I,Ω,U,T,V,g] (by
    intro t ht
    obtain ⟨k,hk,htk,_⟩ := hI.1.2 t ht
    obtain ⟨H,hH⟩ := hT.edges hw hu hcol hp hr hd hJ hh hv hvec hg ht hk
    refine ⟨H,?_⟩
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundTreeEdges]
    exact ⟨k,htk,hH⟩)
  refine hT.thin_nodes hw hf hg hsq hv (fun t v hx => (hvec t v hx).1.1) hI hpos hF ?_
  intro t k H htk hth
  have h := hF' t H hth
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_groundTreeEdges] at h
  obtain ⟨k',hk',he⟩ := h
  obtain rfl := hI.1.single (hF.domain hth) htk hk'
  exact he

/-- The strengthening can be taken with the original stem. -/
theorem groundUltraTree.laver (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hu : ultrafilterOn Ω U) (hcol : groundUltraColors Ω w U)
    (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R)
    (hd : groundDecisionTable R T w B W) (hfin : groundFiniteRows R T w B W)
    (ht : embeds T w) (hf : groundWidth w f) :
    ∃ Q, groundUltraTree Ω w L U s Q ∧ graphAt R Q T ∧ groundThinRows R Q w B W f := by
  obtain ⟨A,J,h,V,hJ,hh,hv,hvec⟩ := hT.readings hw hu hp hr hd hfin
  obtain ⟨Q,S,hQ,hqt,hS,hcov⟩ :=
    hT.read_slalom hw hu hcol hp hr hd ⟨w,hJ.1⟩ hh hv hvec ht hf
  refine ⟨Q,hQ,(hr.at_iff Q T).mpr
    ⟨(hp Q).mpr ⟨s,hQ⟩,(hp T).mpr ⟨s,hT⟩,hqt⟩,?_⟩
  intro i hi a hia D hD
  obtain ⟨X,hX,_⟩ := hS.1.entry hi
  have entry (y : M) (hy : belongs y D) : ∃ d, graphAt J y d ∧ belongs d X := by
    obtain ⟨Z,hzq,hyb,hz⟩ := (hD y).mp hy
    obtain ⟨hzp,_,hsub⟩ := (hr.at_iff _ _).mp hzq
    obtain ⟨t,hZ⟩ := (hp Z).mp hzp
    have htq := hsub t hZ.1
    have hlabel : groundTreeLabel R T B W i y t := ⟨Z,⟨(hr.at_iff Z T).mpr
      ⟨hzp,(hp T).mpr ⟨s,hT⟩,fun x hx => hqt _ (hsub x hx)⟩,hyb,hz⟩,hZ.1⟩
    obtain ⟨v,hv',_⟩ := hv.entry (hqt _ htq)
    have read := hvec t v hv'
    obtain ⟨d,_,hid,_⟩ := read.1.1.2 i hi
    obtain ⟨z,hzd,hr'⟩ := read.2 i d hid
    obtain rfl := hr'.agree hlabel hp hr hu (hd i hi)
    exact ⟨d,hzd,hcov t htq i d X ⟨v,hv',hid⟩ hX⟩
  have hfun : functionOn J A := ⟨w,hJ.1⟩
  refine (ground_injection D X (graphAtF 0 1 2) ![J] (graphAt J)
    (fun _ _ => realize_graphAt _ _ _ _ _) ?_ ?_ (fun _ _ _ _ _ h k => hJ.2 _ _ _ ⟨h,k⟩)).trans
      (hS.2 _ _ hX a hia)
  · intro y hy
    obtain ⟨d,hjd,_⟩ := entry y hy
    exact ⟨d,hjd,fun _ h => hfun.single h hjd⟩
  · intro y hy d hjd
    obtain ⟨b,hb,hbX⟩ := entry y hy
    exact hfun.single hb hjd ▸ hbX

theorem groundUltraPresentation.laver (h : groundUltraPresentation w Ω L U P R t)
    (hw : omegaSet w) (hcol : groundUltraColors Ω w U) : groundLaver P R w := by
  obtain ⟨hΩ,_,hu,_,_,hp,hr,_⟩ := h
  intro T ht B W hd hfin f hf
  obtain ⟨s,hT⟩ := (hp T).mp ht
  obtain ⟨D,hD,_⟩ := ground_sequences Ω hw
  have htw := (hD.countable hw (hΩ.countable hw)).of_subset (hT.subset_sequences hD)
  obtain ⟨Q,_,hqt,hthin⟩ := hT.laver hw hu.1 hcol hp hr hd hfin htw hf
  exact ⟨Q,hqt,hthin⟩

end Michael.Internal
