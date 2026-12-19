module

public import Michael.Forcing.GroundTailFactorThread
public import Michael.Model.GroundTailFactorRealize
public import Michael.Forcing.GroundHistoryUnion

/-!
# Simultaneous mixing of old histories selected by a partial relation

An internally countable range gives one old countable support for
all potential readings. Blank letters complete the table only outside
the downward closure of the relation's domain.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b T C w W₀ I κ K X Y t D F γ δ : M}

theorem GroundLabelRelation.table (f : GroundLabelRelation P R D F)
    (ho : forcingOrder P R b) (hw : omegaSet w)
    (hist : ∀ s, belongs s D → groundHistory s δ C w) :
    ∃ V U, groundDecisionTable R b δ V U ∧
      ∀ a s j x, graphAt F a s → graphAt s j x → groundDecision R b V U j a x := by
  obtain ⟨E,hE⟩ := ground_union₂ δ w
  obtain ⟨A,hA⟩ := ground_union C
  obtain ⟨H,hH⟩ := ground_union A
  obtain ⟨J,hJ⟩ := ground_union H
  obtain ⟨V,hV⟩ := ground_union₂ E J
  have values (s : M) (hs : belongs s D) (j x : M) (h : graphAt s j x) : belongs x V := by
    obtain ⟨U,hU,hx⟩ := (hist _ hs).1.2 j x h
    obtain ⟨z,hz,hpair⟩ := hU
    obtain ⟨e,he⟩ := doubleton_exists j U
    exact (hV x).mpr (.inr ((hJ x).mpr ⟨U,(hH U).mpr ⟨e,(hA e).mpr
      ⟨z,hz,(hpair e).mpr (.inr he)⟩,(he U).mpr (.inr rfl)⟩,hx⟩))
  obtain ⟨e,hew,he⟩ := hw.1.1
  have heV := (hV e).mpr (.inl ((hE e).mpr (.inr hew)))
  obtain ⟨U,hU⟩ := ground_table P V
    (exQ (graphAtF 0 3 6 ⊓ graphAtF 6 4 5) ⊔ (sameF 5 1 ⊓
      notQ (exQ (exQ (graphAtF 2 6 3 ⊓ graphAtF 0 6 7))))) ![F,e,R]
  simp only [exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_not,BoundedFormula.realize_sup,realize_same,realize_graphAt] at hU
  change ∀ a, belongs a P → ∀ j, belongs j V → ∀ x, belongs x V → (atomLookup U a j x ↔
    (∃ s, graphAt F a s ∧ graphAt s j x) ∨ (x=e ∧ ¬∃ r s, graphAt R r a ∧ graphAt F r s)) at hU
  have hd (j : M) (hj : belongs j δ) := (hV j).mpr (.inl ((hE j).mpr (.inl hj)))
  have read (a s j x : M) (h : graphAt F a s) (hx : graphAt s j x) :
      groundDecision R b V U j a x := by
    obtain ⟨ha,hs⟩ := f.entry _ _ h
    have hxV := values s hs j x hx
    exact ⟨ho.2.2.2.2 _ ha,hxV,(hU a ha j (hd j ((hist s hs).1.1.domain hx)) x hxV).mpr
      (.inl ⟨s,h,hx⟩)⟩
  refine ⟨V,U,?_,read⟩
  intro j hj
  constructor
  · rintro a x a' x' ⟨hab,hx,h⟩ ⟨hab',hx',h'⟩ hc
    rcases (hU _ (ho.2.1 _ _ hab).1 j (hd j hj) _ hx).mp h with ⟨s,hs,hsx⟩|⟨rfl,hs⟩ <;>
      rcases (hU _ (ho.2.1 _ _ hab').1 j (hd j hj) _ hx').mp h' with ⟨s',hs',hsx'⟩|⟨rfl,hs'⟩
    · obtain rfl := f.agree _ _ _ _ hs hs' hc
      exact (hist s (f.entry _ _ hs).2).1.1.single hsx hsx'
    · obtain ⟨l,hl,hl'⟩ := hc
      exact (hs' ⟨l,s,hl',f.persistent _ _ _ hs hl⟩).elim
    · obtain ⟨l,hl,hl'⟩ := hc
      exact (hs ⟨l,s',hl,f.persistent _ _ _ hs' hl'⟩).elim
    · rfl
  · intro a ha
    by_cases h : ∃ r s, graphAt R r a ∧ graphAt F r s
    · obtain ⟨r,s,hr,hs⟩ := h
      obtain ⟨x,hx,_⟩ := (hist s (f.entry _ _ hs).2).1.1.entry hj
      exact ⟨r,x,hr,read _ _ _ _ hs hx⟩
    · have haP := (ho.2.1 _ _ ha).1
      exact ⟨a,e,ho.1 a haP,ha,heV,(hU _ haP _ (hd j hj) _ heV).mpr (.inr ⟨rfl,h⟩)⟩

theorem groundHistory.countable_support_envelope (hw : omegaSet w)
    (hd : embeds D w) (hist : ∀ s, belongs s D → groundHistory s δ C w) :
    ∃ E, embeds E w ∧ ∀ s, belongs s D → ∀ j, groundActive s j → belongs j E := by
  obtain ⟨F,hF,hs⟩ := ground_uniformize D (groundSupportF 2 1 0) ![δ] (by
    intro s _
    simp only [realize_groundSupport]
    exact (ground_support s δ).exists)
  simp only [realize_groundSupport] at hs
  change ∀ s A, graphAt F s A → groundSupport A s δ at hs
  obtain ⟨R,hR,_⟩ := hF.range
  obtain ⟨E,hE⟩ := ground_union R
  refine ⟨E,embeds_indexed_union_omega hw hd hF
    (fun s hs' _ ha => (hist s hs').small (hs _ _ ha)) ?_,?_⟩
  · intro j hj
    obtain ⟨A,hA,hjA⟩ := (hE j).mp hj
    obtain ⟨s,hsa⟩ := (hR _).mp hA
    exact ⟨s,hF.domain hsa,A,hsa,hjA⟩
  · rintro s hs' j ⟨x,hx,hne⟩
    obtain ⟨A,hA,_⟩ := hF.entry hs'
    exact (hE j).mpr ⟨A,(hR _).mpr ⟨s,hA⟩,(hs _ _ hA j).mpr
      ⟨(hist s hs').1.1.domain hx,x,hx,hne⟩⟩

variable {p : M}

/-- Realize a family of compatible readings while retaining exactly p
on the initial segment γ. The conclusions are simultaneous for all
old histories with the prescribed reading at their γ-prefix. -/
theorem groundSumIteration.mix_readings (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hγl : groundLayer T C w γ P R) (hγ : ordinalSet γ) (hγδ : isSubset γ δ)
    (hδκ : isSubset δ κ) (ho : forcingOrder P R b)
    (hd : embeds D w) (hist : ∀ s, belongs s D → groundHistory s δ C w)
    (f : GroundLabelRelation P R D F) (hp : belongs p P) :
    ∃ q, groundHistory q δ C w ∧ groundRestriction p q γ ∧
      ∀ a s, graphAt F a s → ∀ j x y u, ¬belongs j γ → graphAt s j x →
        graphAt q j y → groundHistory u j C w → groundRestriction a u γ →
        groundComparison T j u y x ∧ groundComparison T j u x y := by
  obtain ⟨V,U,hu,hread⟩ := f.table ho hs.omega hist
  obtain ⟨E,he,hcover⟩ := groundHistory.countable_support_envelope hs.omega hd hist
  obtain ⟨q,hq,hmix⟩ := h.mix_tail hs hγl hγ hδκ he hu
  obtain ⟨r,⟨hspl,hr,hpr⟩,_⟩ := hq.replace ((hγl.1 p).mp hp) hs.omega hγδ
  refine ⟨r,hr,hpr,?_⟩
  intro a s has j x y u hjγ hx hy hu' ha
  have hjδ := hr.1.1.domain hy
  have hsy := (hspl.outside hjδ hjγ y).mp hy
  obtain ⟨H,hH,hyH,hm⟩ := hmix _ _ hsy
  have hsD := (f.entry _ _ has).2
  have hxH := (hist _ hsD).1.letter hs.alphabet.1 hH hx
  rcases hm with ⟨hnot,hy0⟩|⟨_,hstep⟩
  · have hx0 : isEmptySet x := by
      by_contra hn
      exact (hnot.resolve_right hjγ) (hcover s hsD j ⟨x,hx,hn⟩)
    obtain rfl := hx0.unique hy0
    obtain ⟨z,hz,_⟩ := h.1.1.entry (hδκ j hjδ)
    have e : groundComparison T j u x x := ⟨z,hz,(h.1.2 _ _ hz u hu' H hH x hxH).1⟩
    exact ⟨e,e⟩
  · exact hstep _ _ _ hu' ha hxH (hread _ _ _ _ has hx)

end Michael.Internal
