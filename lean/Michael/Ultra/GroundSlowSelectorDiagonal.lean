module

public import Michael.Ultra.GroundSlowRows
public import Michael.Ultra.GroundFullUltrafilter
public import Michael.Ultra.GroundBaireBounds

/-! # A single old bound for all internally countably many node selectors -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u

variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω w U T S C L F : M}

theorem ground_countable_baire_family_bound (hw : omegaSet w) (hc : embeds T w)
    (hF : ∀ s f, graphAt F s f → functionGraph f w w)
    (ht : functionOn F T) :
    ∃ a, groundMonPlus w a ∧ ∀ s f, graphAt F s f → groundEventuallyLE f a w := by
  obtain ⟨e,he⟩ := hc
  let φ : Code 6 := belongsF 5 0 ⊓ (allQ <| impQ (belongsF 6 1) <|
    allQ <| impQ (graphAtF 2 6 7) <| impQ (belongsF 7 4) <|
      allQ <| impQ (graphAtF 3 6 8) <|
      allQ <| impQ (graphAtF 8 4 9) (belongsF 9 5))
  have hv (i b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,T,e,F] i) b) ↔
      belongs b w ∧ ∀ s, belongs s T → ∀ j, graphAt e s j → belongs j i →
        ∀ f, graphAt F s f → ∀ a, graphAt f i a → belongs a b := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    rfl
  obtain ⟨b,hb,h⟩ := ground_uniformize w φ ![w,T,e,F] (by
    intro i hi
    simp only [hv]
    obtain ⟨D,hd⟩ := ground_separate T (exQ (graphAtF 0 2 3 ⊓ belongsF 3 1)) ![e,i]
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs] at hd
    have hd' : groundFinite D w := by
      refine ⟨i,hi,ground_injection D i (graphAtF 0 1 2) ![e] (graphAt e)
        (fun _ _ => realize_graphAt _ _ _ _ _) ?_ ?_ ?_⟩
      · exact fun s hs => (show functionOn e T from ⟨w,he.1⟩).entry ((hd s).mp hs).1
      · intro s hs j hj
        obtain ⟨hs,j',hj',hji⟩ := (hd s).mp hs
        exact (he.1.single hs hj' hj) ▸ hji
      · exact fun _ _ _ _ _ h1 h2 => he.2 _ _ _ ⟨h1,h2⟩
    let ψ : Code 4 := exQ (graphAtF 0 2 4 ⊓ graphAtF 4 1 3)
    have hψ (s v : M) : ψ.Realize default (Fin.snoc (Fin.snoc ![F,i] s) v) ↔
        ∃ f, graphAt F s f ∧ graphAt f i v := by
      simp only [ψ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
      rfl
    obtain ⟨V,hV,hgraph⟩ := ground_definable_function D w ψ ![F,i]
      (fun s v => ∃ f, graphAt F s f ∧ graphAt f i v) hψ
      (fun s hs => by
        have hsT := ((hd s).mp hs).1
        obtain ⟨f,hf,_⟩ := ht.entry hsT
        obtain ⟨v,_,hv,hu⟩ := (hF s f hf).2 i hi
        refine ⟨v,⟨f,hf,hv⟩,?_⟩
        rintro v' ⟨f',hf',hv'⟩
        obtain rfl := ht.single hf' hf
        exact hu _ hv')
      (by rintro s _ v ⟨f,hf,hv⟩; exact (hF s f hf).value hi hv)
    obtain ⟨d,hwd,hh⟩ := hd'.values_bounded hw hV
    exact ⟨d,hwd,fun s hs j hj hji f hf c hfc =>
      hh s c ((hd s).mpr ⟨hs,j,hj,hji⟩)
        ((hgraph s ((hd s).mpr ⟨hs,j,hj,hji⟩) c).mpr ⟨f,hf,hfc⟩)⟩)
  simp only [hv] at h
  have hb' := hb.bounded_by (fun _ _ hia => (h _ _ hia).1)
  obtain ⟨a,ha,hab⟩ := ground_monotone_envelope hw hb'
  refine ⟨a,ha,?_⟩
  intro s f hsf
  have hs := ht.domain hsf
  obtain ⟨j,hj,hej,_⟩ := he.1.2 s hs
  obtain ⟨N,hN,hNs⟩ := hw.1.2 j hj
  refine ⟨N,hN,fun i hi hin c d hfc had => ?_⟩
  have hji : belongs j i := by
    rcases ground_ordinal_compare (hw.member_ordinal hj) (hw.member_ordinal hi) with hh|hh|hh
    · exact hh
    · exact (hin ((hNs i).mpr (.inr hh.symm))).elim
    · exact (hin ((hNs i).mpr (.inl hh))).elim
  obtain ⟨p,hp,hbp,_⟩ := hb'.2 i hi
  have hcp := (hw.member_ordinal hp).1 c ((h _ _ hbp).2 s hs j hej hji f hsf c hfc)
  exact fun x hx => hab i p d hbp had x (hcp x hx)

theorem groundUltraSelectors.slow_diagonal (h : groundUltraSelectors Ω w U)
    (hu : ultrafilterOn Ω U) (hΩ : groundUltraEntries w Ω)
    (hw : omegaSet w) (hc : embeds T w) (hS : functionOn S T)
    (hSel : ∀ s B, graphAt S s B → groundFinitePick Ω w B)
    {T' : M} (hTT : isSubset T T') (hC : functionGraph C T' w) (hL : functionGraph L T' w) :
    ∃ a, groundMonPlus w a ∧ ∀ q, groundBairePlus w q →
      ∀ s B r l, belongs s T → graphAt S s B → graphAt C s r → graphAt L s l →
        ∃ A, belongs A U ∧ ∀ e m D t, belongs e A → pairCode e m D →
          belongs t D → graphAt B e t → groundSlowTest l m r t a q := by
  let φ : Code 6 := groundMonPlusF 0 5 ⊓ (allQ <| impQ (graphAtF 2 4 6) <|
    allQ <| impQ (functionGraphF 7 0 0) <|
    allQ <| impQ (belongsF 8 0) <|
    exQ <| belongsF 9 1 ⊓ (allQ <| impQ (belongsF 10 9) (groundSelectorTestF 6 5 7 8 10)))
  have hv (s f : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,U,S,Ω] s) f) ↔
      groundMonPlus w f ∧ ∀ B, graphAt S s B → ∀ q, functionGraph q w w →
        ∀ N, belongs N w → ∃ A, belongs A U ∧ ∀ e, belongs e A →
          groundSelectorTest B f q N e := by
    simp only [φ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,
      realize_graphAt,realize_groundMonPlus,realize_functionGraph,realize_groundSelectorTest]
    rfl
  obtain ⟨F,hF,hFa⟩ := ground_uniformize T φ ![w,U,S,Ω] (by
    intro s hs
    obtain ⟨B,hB,hBu⟩ := hS.entry hs
    obtain ⟨f,hf,hq⟩ := h B (hSel s B hB)
    exact ⟨f,(hv _ _).mpr ⟨hf,fun B' hB' => (hBu _ hB') ▸ hq⟩⟩)
  simp only [hv] at hFa
  obtain ⟨a,ha,ha'⟩ := ground_countable_baire_family_bound hw hc
    (fun s f hsf => (hFa s f hsf).1.1) hF
  refine ⟨a,ha,?_⟩
  intro q hq s B r l hs hSB hCr hLl
  obtain ⟨f,hsf,_⟩ := hF.entry hs
  obtain ⟨N,hN,hfa⟩ := ha' s f hsf
  obtain ⟨J,hJ,hNJ,hrJ⟩ := hw.bound_step hN (hC.value (hTT s hs) hCr)
  obtain ⟨K,hK,hJK,hlK⟩ := hw.bound_step hJ (hL.value (hTT s hs) hLl)
  obtain ⟨A,hA,hgood⟩ := (hFa s f hsf).2 B hSB q hq.1 K hK
  refine ⟨A,hA,fun e m D t he hE ht hBt => ?_⟩
  obtain ⟨k,H,hp,hrow⟩ := (hΩ e).mp (hu.typed A hA e he)
  obtain ⟨rfl,rfl⟩ := hp.inj hE
  exact (hgood e he _ _ hp t ht hBt).slow_test hw hrow.1
    ((hw.member_ordinal hK).1 l hlK)
    (fun x hx => hJK x ((hw.member_ordinal hJ).1 r hrJ x hx))
    (hFa s f hsf).1.1 ha
    (fun i hi hn => hfa i hi (fun hin => hn (hJK i (hNJ i hin)))) hq

end Michael.Internal
