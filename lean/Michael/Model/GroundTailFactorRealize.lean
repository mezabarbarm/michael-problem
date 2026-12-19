module

public import Michael.Forcing.GroundTailFactorMix
public import Michael.Model.GroundTailFactorHistory

/-!
# Ground realization of a countably supported tail in an extension

There is no external recursion over the ordinal δ of the ground model,
and no countable directedness assumption on the prefix generic.  First
mix all rows on an *old* countable envelope, uniformly in the ground
membership language.  This part works even for ill-founded ground models.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {T C w K κ X Y t W₀ I γ δ P R D c V W : M}

def groundTailMixture (T C w γ D R c V W j y : M) : Prop :=
  ∃ U, graphAt C j U ∧ belongs y U ∧
    (((¬belongs j D ∨ belongs j γ) ∧ isEmptySet y) ∨
      ((belongs j D ∧ ¬belongs j γ) ∧
        ∀ a p x, groundHistory a j C w → groundRestriction p a γ →
          belongs x U → groundDecision R c V W j p x →
          groundComparison T j a y x ∧ groundComparison T j a x y))

def groundTailMixtureF : Code 11 :=
  exQ (graphAtF 1 9 11 ⊓ (belongsF 10 11 ⊓
    (((notQ (belongsF 9 4) ⊔ belongsF 9 3) ⊓ isEmptySetF 10) ⊔
     ((belongsF 9 4 ⊓ notQ (belongsF 9 3)) ⊓
       allQ (allQ (allQ (impQ (groundHistoryF 12 9 1 2) (impQ (groundRestrictionF 13 12 3)
         (impQ (belongsF 14 11) (impQ (groundDecisionF 5 6 7 8 9 13 14)
           (groundComparisonF 0 9 12 10 14 ⊓ groundComparisonF 0 9 12 14 10)))))))))))

omit [M ⊨ ZFC.theory] in
theorem realize_groundTailMixture (a : Empty → M) (v : Fin 11 → M) :
    groundTailMixtureF.Realize a v ↔
      groundTailMixture (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) := by
  simp only [groundTailMixtureF,groundTailMixture,exQ,allQ,notQ,impQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_not,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_graphAt,realize_belongs,
    realize_isEmptySet,realize_groundHistory,realize_groundRestriction,realize_groundDecision,
    realize_groundComparison]
  rfl

/-- Build one old history for the whole decision table, with no new support outside D. -/
theorem groundSumIteration.mix_tail (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hγl : groundLayer T C w γ P R) (hγ : ordinalSet γ) (hδκ : isSubset δ κ)
    (hd : embeds D w) (hrow : groundDecisionTable R c δ V W) :
    ∃ q, groundHistory q δ C w ∧ ∀ j y, graphAt q j y →
      groundTailMixture T C w γ D R c V W j y := by
  have hκ := hs.second.cardinal.1
  have step (j : M) (hj : belongs j δ) : ∃ y, groundTailMixture T C w γ D R c V W j y := by
    have hjκ := hδκ j hj
    by_cases hdj : belongs j D ∧ ¬belongs j γ
    · have hγj : isSubset γ j := by
        rcases ground_ordinal_compare hγ (hκ.member hjκ) with h|rfl|h
        · exact (hκ.member hjκ).1 _ h
        · exact fun _ h => h
        · exact (hdj.2 h).elim
      obtain ⟨A,B,b,F,hf⟩ := hs.prefixStage h.1 h.2.2.1 h.2.2.2.1 hjκ
      obtain ⟨_,_,_,_,U,_,_,_,hT,hC,_,hst⟩ := h.stage hjκ hf
      obtain ⟨π,hπ,_⟩ := ground_history_projection hf.histories hγl.1 hγj
      have hπp := hπ.projection hs.omega hs.alphabet h.1 (hκ.1 _ hjκ) hγj
        hγ.1 hf.histories hγl.1 hf.relation hγl.2
      obtain ⟨y,hy,hm⟩ := hst.mix_row hf.order.preorder hπp hrow hj
      refine ⟨y,U,hC,hy,.inr ⟨hdj,?_⟩⟩
      intro a p x ha hp hx hd
      have e := hm a p x ((hπ.at_iff hf.histories ((hf.histories a).mpr ha) p).mpr hp) hx hd
      exact ⟨⟨_,hT,e.1⟩,⟨_,hT,e.2⟩⟩
    · obtain ⟨e,_,he⟩ := hs.omega.1.1
      obtain ⟨U,hu,_⟩ := hs.alphabet.coordinate hκ hjκ
      refine ⟨e,U,hu,hs.alphabet.blank he hu,.inl ⟨?_,he⟩⟩
      by_cases hD : belongs j D
      · exact .inr (Classical.byContradiction (fun hn => hdj ⟨hD,hn⟩))
      · exact .inl hD
  obtain ⟨q,hq,hM⟩ := ground_uniformize δ groundTailMixtureF ![T,C,w,γ,D,R,c,V,W] (by
    intro j hj
    simp only [realize_groundTailMixture]
    exact step j hj)
  simp only [realize_groundTailMixture] at hM
  change ∀ j y, graphAt q j y → groundTailMixture T C w γ D R c V W j y at hM
  obtain ⟨A,hA,_⟩ := ground_support q δ
  refine ⟨q,⟨⟨hq,?_⟩,A,hA,hd.of_subset ?_⟩,hM⟩
  · intro j y hy
    obtain ⟨U,hU,hy,_⟩ := hM j y hy
    exact ⟨U,hU,hy⟩
  · intro j hj
    obtain ⟨_,y,hy,he⟩ := (hA j).mp hj
    obtain ⟨_,_,_,h|h⟩ := hM j y hy
    · exact (he h.2).elim
    · exact h.1.1

variable {G : Set M} {b : M} [Countable M]

/-- One prefix condition decides an entire old piece of a new function.
Taking separate deciding conditions and meeting them would be invalid. -/
theorem GroundGeneric.decide_tail (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
    (f : GroundName P) (s γ : M)
    (he : ∀ j x, ¬belongs j γ → graphAt s j x →
      graphAt (hg.interpret ho.preorder f) (hg.embed ho j) (hg.embed ho x)) :
    ∃ v ∈ G, ∀ p, graphAt R p v → ∀ j x, ¬belongs j γ → graphAt s j x →
      ho.decidesValue p f j x := by
  let φ : Code 3 := allQ (allQ (impQ (notQ (belongsF 3 0))
    (impQ (graphAtF 1 3 4) (graphAtF 2 3 4))))
  let u : Fin 3 → GroundName P := ![ho.check γ,ho.check s,f]
  have sem {H : Set M} (hh : GroundGeneric P R H) :
      φ.Realize default (hh.interpret ho.preorder ∘ u) ↔
        ∀ j x, ¬belongs j (hh.embed ho γ) → graphAt (hh.embed ho s) j x →
          graphAt (hh.interpret ho.preorder f) j x := by
    simp only [φ,allQ,impQ,notQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,realize_graphAt,realize_belongs]
    rfl
  obtain ⟨v,hv,hvf⟩ := (hg.truth ho.preorder φ u).mp ((sem hg).mpr (by
    intro j x hj hx
    obtain ⟨l,y,hly,rfl,rfl⟩ := (hg.graph_embed_iff ho s j x).mp hx
    exact he l y (fun hl => hj ((hg.embed_mem ho _ _).mpr hl)) hly))
  refine ⟨v,hv,?_⟩
  intro p hp j x hj hx
  let q : Fin 3 → GroundName P := ![f,ho.check j,ho.check x]
  have eq : Subtype.val ∘ q = ![f.val,(ho.check j).val,(ho.check x).val] := by
    funext i
    fin_cases i <;> rfl
  unfold forcingOrder.decidesValue groundForcedGraph
  rw [←eq]
  apply (groundForces_iff_generics ho.preorder (ho.2.1 _ _ hp).1 _ q).mpr
  intro H hh hpH
  rw [realize_graphAt]
  have hφ := (sem hh).mp ((hh.truth ho.preorder φ u).mpr ⟨p,hpH,hvf.strengthen ho.preorder hp⟩)
  exact hφ _ _ (fun h => hj ((hh.embed_mem ho _ _).mp h)) ((hh.embed_graph ho _ _ _).mpr hx)

/-- A single check of an old condition codes the new tail. Any old
partial graph contained in that tail can be compared simultaneously,
in both directions, below one condition of the original generic.
The prefix condition may depend on the old partial graph; the code q
does not depend on it. -/
theorem groundSumIteration.realize_tail (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hγl : groundLayer T C w γ P R) (hγ : ordinalSet γ)
    (hγδ : isSubset γ δ) (hδκ : isSubset δ κ)
    (hg : GroundGeneric P R G) (ho : forcingOrder P R b) (hm : groundMasterSupply P R w)
    {f : hg.Extension ho.preorder}
    (hf : groundHistory f (hg.embed ho δ) (hg.embed ho C) (hg.embed ho w)) :
    ∃ q c, groundHistory q δ C w ∧ groundRestriction c q γ ∧ c ∈ G ∧
      ∀ s, (∀ j x, ¬belongs j γ → graphAt s j x → graphAt f (hg.embed ho j) (hg.embed ho x)) →
        ∃ v ∈ G, graphAt R v c ∧ ∀ p, graphAt R p v → ∀ j x y a, ¬belongs j γ →
          graphAt s j x → graphAt q j y → groundHistory a j C w → groundRestriction p a γ →
          groundComparison T j a y x ∧ groundComparison T j a x y := by
  let _ := hg.zfc ho
  obtain ⟨U,hU,_⟩ := hs.alphabet.1.range
  obtain ⟨V,hV⟩ := ground_union U
  have image {i x} (hx : graphAt f i x) :
      ∃ B, graphAt (hg.embed ho C) i (hg.embed ho B) ∧
        belongs x (hg.embed ho B) ∧ belongs x (hg.embed ho V) := by
    obtain ⟨B,hB,hxB⟩ := hf.1.2 i x hx
    obtain ⟨j,Y,hY,rfl,rfl⟩ := (hg.graph_embed_iff ho C _ _).mp hB
    obtain ⟨y,hy,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp hxB
    exact ⟨Y,hB,hxB,(hg.embed_mem ho _ _).mpr ((hV _).mpr ⟨Y,(hU _).mpr ⟨j,hY⟩,hy⟩)⟩
  have hfV : functionGraph f (hg.embed ho δ) (hg.embed ho V) := by
    obtain ⟨_,hf'⟩ := hf.1.1
    constructor
    · intro a ha
      obtain ⟨j,hj,x,_,hx⟩ := hf'.1 a ha
      obtain ⟨_,_,_,hV⟩ := image (show graphAt f j x from ⟨a,ha,hx⟩)
      exact ⟨j,hj,x,hV,hx⟩
    · intro j hj
      obtain ⟨x,_,hx,hu⟩ := hf'.2 j hj
      obtain ⟨_,_,_,hV⟩ := image hx
      exact ⟨x,hV,hx,hu⟩
  obtain ⟨A,hA,hAw⟩ := hf.2
  obtain ⟨D,_,hDw,hcover⟩ := hg.countable_ground_envelope ho hs.omega hm hA.subset hAw
  obtain ⟨l,rfl⟩ := hg.interpret_surjective ho.preorder f
  obtain ⟨c,hc,hcf⟩ := (hg.function_iff ho l δ V).mp hfV
  obtain ⟨W,hW,hWe⟩ := hcf.table
  obtain ⟨q,hq,hmix⟩ := h.mix_tail hs hγl hγ hδκ hDw hW
  obtain ⟨q',⟨hspl,hq',hcq⟩,_⟩ := hq.replace ((hγl.1 _).mp (hg.domain hc)) hs.omega hγδ
  refine ⟨q',c,hq',hcq,hc,?_⟩
  intro s hs'
  obtain ⟨v,hv,hvel⟩ := hg.decide_tail ho l s γ hs'
  obtain ⟨u,hu,huc,huv⟩ := hg.directed hc hv
  refine ⟨u,hu,huc,?_⟩
  intro p hp j x y a hj hx hy ha hr
  have hjδ := hq'.1.1.domain hy
  have hjf := hs' j x hj hx
  obtain ⟨B,hB,hxB,hxV⟩ := image hjf
  have hjB := (hg.embed_graph ho _ _ _).mp hB
  obtain ⟨E,hE,hyE,hE'⟩ := hmix j y ((hspl.outside hjδ hj y).mp hy)
  obtain rfl := hs.alphabet.1.single hjB hE
  rcases hE' with ⟨hnot,hy0⟩ | ⟨_,he⟩
  · have hnD := hnot.resolve_right hj
    have he : isEmptySet (hg.embed ho x) := by
      by_contra hn
      have hjA := (hA _).mpr ⟨(hg.embed_mem ho _ _).mpr hjδ,_,hjf,hn⟩
      exact hnD ((hg.embed_mem ho _ _).mp (hcover _ hjA))
    obtain rfl := hg.embed_injective ho (he.unique (hg.embed_empty ho hy0))
    obtain ⟨z,hz,_⟩ := h.1.1.entry (hδκ j hjδ)
    have e : groundComparison T j a x x := ⟨z,hz,(h.1.2 _ _ hz a ha _ hE x hyE).1⟩
    exact ⟨e,e⟩
  · have hval := hvel p (ho.2.2.1 _ _ _ hp huv) j x hj hx
    have hv' := (hg.embed_mem ho _ _).mp hxV
    exact he a p x ha hr ((hg.embed_mem ho _ _).mp hxB)
      ⟨ho.2.2.1 _ _ _ hp huc,hv',(hWe p (ho.2.1 _ _ hp).1 j hjδ x hv').mpr hval⟩

end Michael.Internal
