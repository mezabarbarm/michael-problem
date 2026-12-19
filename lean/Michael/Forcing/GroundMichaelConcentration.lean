module

public import Michael.Forcing.GroundMichaelRegular

/-! # Concentration on the finite sequences

A countable subfamily covering all finite sequences leaves only boundedly
many indices of the escaping family uncovered. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {B w K F T U V A C a b e g f n m S P X D i j k l s t x y z u r d : M}

def groundWordSpace (X S F : M) : Prop :=
  ∀ x, belongs x X ↔ belongs x S ∨ ∃ a, graphAt F a x

theorem ground_word_space (hF : functionGraph F K B) (S : M) :
    ∃ X, groundWordSpace X S F := by
  obtain ⟨R,hR,_⟩ := (show functionOn F K from ⟨B,hF⟩).range
  obtain ⟨X,hX⟩ := ground_union₂ S R
  exact ⟨X,fun x => (hX x).trans (or_congr Iff.rfl (hR x))⟩

theorem groundWordSpace.word_set (hX : groundWordSpace X S F)
    (hS : groundSequences S w w) (hB : baireSpace B w) (hF : functionGraph F K B) :
    groundWordSet X w := by
  intro x hx
  rcases (hX x).mp hx with h | ⟨a,h⟩
  · obtain ⟨i,hi,hi'⟩ := (hS x).mp h
    exact ⟨i,.inr hi,hi'⟩
  · exact ⟨w,.inl rfl,(hB _).mp (hF.value ((show functionOn F K from ⟨B,hF⟩).domain h) h)⟩

private theorem word_cover_selection (hc : covers K V) (ha : isSubset A K) :
    ∃ g D, functionOn g A ∧ groundRange g D ∧ isSubset D V ∧ embeds D A ∧
      covers A D ∧ ∀ n U, graphAt g n U → belongs n U := by
  obtain ⟨g,hg,he⟩ := ground_uniformize A (belongsF 2 0 ⊓ belongsF 1 2) ![V]
    (fun x hx => by
      simp only [BoundedFormula.realize_inf,realize_belongs]
      exact hc x (ha x hx))
  simp only [BoundedFormula.realize_inf,realize_belongs] at he
  have hg' (n U : M) (h : graphAt g n U) : belongs U V ∧ belongs n U := he n U h
  obtain ⟨D,hD,_⟩ := hg.range
  refine ⟨g,D,hg,hD,?_,(hg.onto hD).reverse,?_,fun n U h => (hg' n U h).2⟩
  · intro U hu
    obtain ⟨n,h⟩ := (hD U).mp hu
    exact (hg' n U h).1
  · intro n hn
    obtain ⟨U,hu,_⟩ := hg.entry hn
    exact ⟨U,(hD U).mpr ⟨n,hu⟩,(hg' n U hu).2⟩


private theorem uncovered_word_bound (ht : groundWordTopology X w T) (hw : omegaSet w)
    (hS : groundSequences S w w) (hB : baireSpace B w)
    (hD : isSubset D T) (hcov : covers S D) :
    ∃ g, belongs g B ∧ ∀ f, belongs f X → belongs f B → (¬∃ U, belongs U D ∧ belongs f U) →
      ∀ i, belongs i w → ∀ u v, graphAt f i u → graphAt g i v → belongs u v := by
  let φ : Code 5 := belongsF 4 0 ⊓ exQ (exQ
    (functionGraphF 3 5 0 ⊓ (belongsF 6 2 ⊓ (belongsF 3 6 ⊓ allQ (impQ
      (belongsF 7 1 ⊓ groundAfterCutF 3 5 4 7) (belongsF 7 6))))))
  have hφ (s m : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,X,D] s) m) ↔
      belongs m w ∧ ∃ i U, functionGraph s i w ∧ belongs U D ∧ belongs s U ∧
        ∀ f, belongs f X ∧ groundAfterCut s i m f → belongs f U := by
    simp only [φ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
      BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,
      realize_functionGraph,realize_groundAfterCut]
    rfl
  obtain ⟨t,⟨Y,hY⟩,he⟩ := ground_uniformize S φ ![w,X,D] (by
    intro s hs
    obtain ⟨i,hi,hsi⟩ := (hS s).mp hs
    obtain ⟨U,hu,hsu⟩ := hcov s hs
    obtain ⟨m,hm,hms⟩ := ((ht U).mp (hD U hu)).2 s i hsu hi hsi
    exact ⟨m,(hφ _ _).mpr ⟨hm,i,U,hsi,hu,hsu,fun f h => hms f h.1 h.2⟩⟩)
  simp only [hφ] at he
  have ht' := hY.restrict_range (C := w) (fun s m hsm => (he s m hsm).1)
  obtain ⟨A,hA⟩ := ground_separate B (belongsF 2 0 ⊓ notQ (exQ
    (belongsF 3 1 ⊓ belongsF 2 3))) ![X,D]
  simp only [notQ,exQ,BoundedFormula.realize_not,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_belongs] at hA
  have ha (f : M) : belongs f A ↔ belongs f B ∧ belongs f X ∧
      ¬∃ U, belongs U D ∧ belongs f U := hA f
  obtain ⟨g,hg,hg'⟩ := ground_cut_bound hw hS
    (fun f hf => (hB f).mp ((ha f).mp hf).1) ht' (by
      intro s i _ hsi m hsm f hf hc
      obtain ⟨_,j,U,hsj,hu,_,hU⟩ := he s m hsm
      have e := hsj.domain_unique hsi
      subst j
      obtain ⟨_,hfX,hn⟩ := (ha f).mp hf
      exact hn ⟨U,hu,hU _ ⟨hfX,hc⟩⟩)
  exact ⟨g,(hB g).mpr hg,fun f hfx hfb hn => hg' f ((ha f).mpr ⟨hfb,hfx,hn⟩)⟩

theorem groundWordTopology.lindelof (ht : groundWordTopology X w T) (hw : omegaSet w)
    (hS : groundSequences S w w) (hB : baireSpace B w)
    (hK : groundHartogs w K) (hF : groundEscaping F K B w)
    (hX : groundWordSpace X S F) : lindelof X T w := by
  rintro V ⟨hv,hc⟩
  have hSX : isSubset S X := fun s hs => (hX s).mpr (.inl hs)
  obtain ⟨_,D,_,_,hDV,hDS,hcov,_⟩ := word_cover_selection hc hSX
  have hDw := hDS.trans (groundSequences.countable hw (embeds.refl w) hS)
  obtain ⟨g,hg,hg'⟩ := uncovered_word_bound ht hw hS hB (fun x hx => hv x (hDV x hx)) hcov
  obtain ⟨b,hb,escape⟩ := hF.2 g hg
  obtain ⟨d,hd⟩ := ground_successor b
  have hdK := hK.limit hw.indexSize hb hd
  have hFK : functionOn F K := ⟨B,hF.1⟩
  obtain ⟨r,hr,he⟩ := ground_uniformize d
    (belongsF 3 0 ⊓ exQ (graphAtF 1 2 4 ⊓ belongsF 4 3)) ![V,F] (by
      intro a ha
      obtain ⟨f,_,haf,_⟩ := hF.1.2 a (hK.cardinal.1.1 d hdK a ha)
      obtain ⟨U,hu,hfu⟩ := hc f ((hX f).mpr (.inr ⟨a,haf⟩))
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_belongs]
      exact ⟨U,hu,f,haf,hfu⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs] at he
  have he' (a U : M) (hr' : graphAt r a U) :
      belongs U V ∧ ∃ f, graphAt F a f ∧ belongs f U := he a U hr'
  obtain ⟨E,hE,_⟩ := hr.range
  obtain ⟨W,hW⟩ := ground_union₂ D E
  have hEV : isSubset E V := by
    intro U hu
    obtain ⟨a,ha⟩ := (hE U).mp hu
    exact (he' a U ha).1
  refine ⟨W,fun U hu => ((hW U).mp hu).elim (hDV U) (hEV U),
    embeds_union_omega hw hDw ((hr.onto hE).reverse.trans (hK.small _ hdK))
      (fun U hu => (hW U).mp hu),?_⟩
  intro f hf
  by_cases h : ∃ U, belongs U D ∧ belongs f U
  · obtain ⟨U,hu,hfu⟩ := h
    exact ⟨U,(hW U).mpr (.inl hu),hfu⟩
  obtain ⟨a,haf⟩ := ((hX f).mp hf).resolve_left (fun hs => h (hcov f hs))
  have ha := hFK.domain haf
  have had : belongs a d := by
    rcases ground_ordinal_compare (hK.cardinal.1.member ha) (hK.cardinal.1.member hb)
      with e|e|e
    · exact (hd a).mpr (.inl e)
    · exact (hd a).mpr (.inr e)
    · obtain ⟨i,hi,u,v,hgu,hfv,huv⟩ := escape a ha e f haf
      have hfb := hF.1.value ha haf
      have hvu := hg' f hf hfb h i hi v u hfv hgu
      exact (ground_not_self u ((hw.member_ordinal (((hB _).mp hg).value hi hgu)).1 v hvu u huv)).elim
  obtain ⟨U,hu,_⟩ := hr.entry had
  obtain ⟨_,f',haf',hf'U⟩ := he' a U hu
  have e := hFK.single haf haf'
  subst f'
  exact ⟨U,(hW U).mpr (.inr ((hE U).mpr ⟨a,hu⟩)),hf'U⟩

end Michael.Internal
