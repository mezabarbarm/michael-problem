module

public import Michael.Forcing.GroundMichaelPositiveTopology

/-! # Cover the natural points first and then one countable ordinal -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {B w K F T U V A C a b e g f n m S P X D : M}

private theorem small_cover_selection (hc : covers K V) (ha : isSubset A K) :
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

theorem groundMichaelTopology.lindelof (ht : groundMichaelTopology F K w T)
    (hw : omegaSet w) (hB : baireSpace B w) (hK : groundHartogs w K)
    (hF : groundEscaping F K B w) : lindelof K T w := by
  rintro V ⟨hv,hc⟩
  have hwK := hK.above hw.ordinal
  obtain ⟨g,D,hg,hD,hDV,hDw,hcov,hnU⟩ := small_cover_selection hc (hK.cardinal.1.1 w hwK)
  let φ : Code 6 := belongsF 5 0 ⊓ exQ (graphAtF 3 4 6 ⊓ allQ (impQ
    (belongsF 7 1 ⊓ (notQ (belongsF 7 0) ⊓
      exQ (exQ (graphAtF 2 7 8 ⊓ (graphAtF 8 4 9 ⊓ belongsF 5 9)))))
    (belongsF 7 6)))
  have hφ (n m : M) : φ.Realize default (Fin.snoc (Fin.snoc ![w,K,F,g] n) m) ↔
      belongs m w ∧ ∃ U, graphAt g n U ∧ ∀ a, groundTailAt F K w n m a → belongs a U := by
    simp only [φ,groundTailAt,exQ,allQ,impQ,notQ,BoundedFormula.realize_ex,
      BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    rfl
  obtain ⟨f,⟨Y,hy⟩,hf⟩ := ground_uniformize w φ ![w,K,F,g] (by
    intro n hn
    obtain ⟨U,hu,_⟩ := hg.entry hn
    have huT := hv U (hDV _ ((hD U).mpr ⟨n,hu⟩))
    obtain ⟨m,hm,hmu⟩ := ((ht U).mp huT).2 n hn (hnU _ _ hu)
    exact ⟨m,(hφ n m).mpr ⟨hm,U,hu,hmu⟩⟩)
  simp only [hφ] at hf
  have hfB := (hB f).mpr (hy.restrict_range fun i j hij => (hf i j hij).1)
  obtain ⟨b,hb,escape⟩ := hF.2 f hfB
  obtain ⟨d,hd,hbd,hwd⟩ := hK.pair_bound hw.indexSize hb hwK
  obtain ⟨_,E,_,_,hEV,hEd,hE,_⟩ := small_cover_selection hc (hK.cardinal.1.1 d hd)
  obtain ⟨W,hW⟩ := ground_union₂ D E
  refine ⟨W,fun U hu => ((hW U).mp hu).elim (hDV U) (hEV U),
    embeds_union_omega hw hDw (hEd.trans (hK.small _ hd)) (fun U hu => (hW U).mp hu),?_⟩
  intro a ha
  by_cases had : belongs a d
  · obtain ⟨U,hu,hau⟩ := hE a had
    exact ⟨U,(hW U).mpr (.inr hu),hau⟩
  have hda : isSubset d a := by
    rcases ground_ordinal_compare (hK.cardinal.1.member hd) (hK.cardinal.1.member ha)
      with h | e | h
    · exact (hK.cardinal.1.member ha).1 d h
    · exact e ▸ (show isSubset d d from fun _ => id)
    · exact (had h).elim
  have han : ¬belongs a w := fun hw => had ((hK.cardinal.1.member hd).1 w hwd a hw)
  obtain ⟨r,_,har,_⟩ := hF.1.2 a ha
  obtain ⟨n,_,m,u,hnm,hnu,hmu⟩ := escape a ha (hda _ hbd) r har
  obtain ⟨U,hu,hau⟩ := (hf n m hnm).2
  exact ⟨U,(hW U).mpr (.inl ((hD U).mpr ⟨n,hu⟩)),hau a ⟨ha,han,r,u,har,hnu,hmu⟩⟩

end Michael.Internal
