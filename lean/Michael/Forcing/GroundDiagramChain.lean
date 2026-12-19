module

public import Michael.Forcing.GroundDiagramSize

/-!
# Chain condition from masters for the coordinate decisions

For each member of an antichain, choose a diagram on the indicated
prefix. A small set of representatives is selected by uniformizing
the inverse of the internal diagram map. Matching gives the required
common prefix refinements.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R T C w B K κ I L β D F H z : M}

theorem functionOn.representatives (hf : functionOn F D)
    (hh : ∀ p E, graphAt F p E → isSubset E H ∧ embeds E w)
    (hs : groundIndexSystem w B K κ I C) (hH : embeds H K) :
    ∃ U, isSubset U D ∧ embeds U K ∧
      ∀ p, belongs p D → ∃ q, belongs q U ∧ ∃ E, graphAt F p E ∧ graphAt F q E := by
  obtain ⟨Y,hY,_⟩ := hf.range
  have hy : embeds Y K := by
    apply hs.countable_subsets hH
    intro E hE
    obtain ⟨p,hp⟩ := (hY E).mp hE
    exact hh p E hp
  obtain ⟨G,hG,he⟩ := ground_uniformize Y (graphAtF 0 2 1) ![F] (by
    intro E hE
    simp only [realize_graphAt]
    exact (hY E).mp hE)
  simp only [realize_graphAt] at he
  obtain ⟨U,hu,_⟩ := hG.range
  refine ⟨U,?_,(hG.onto hu).reverse.trans hy,?_⟩
  · intro q hq
    obtain ⟨E,hE⟩ := (hu q).mp hq
    exact hf.domain (he E q hE)
  · intro p hp
    obtain ⟨E,hpE,_⟩ := hf.entry hp
    obtain ⟨q,hq,_⟩ := hG.entry ((hY E).mpr ⟨p,hpE⟩)
    exact ⟨q,(hu q).mpr ⟨E,hq⟩,E,hpE,he E q hq⟩

theorem groundIndexSystem.cover_of_diagrams (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hl : groundLabeled T C K w κ L) (hβ : belongs β κ) (hd : isSubset D P)
    (hm : ∀ p, belongs p P → ∃ f q, graphAt R q p ∧ functionGraph f w P ∧
      graphAt f z p ∧ groundListMaster L R K f q β) :
    ∃ U, groundPrefixCover P T D β U ∧ embeds U K := by
  obtain ⟨H,hs,hH⟩ := h.diagram_space hβ
  let φ : Code 9 := isSubsetF 8 6 ⊓ (embedsF 8 3 ⊓ groundDiagramOfF 0 1 2 3 4 5 7 8)
  have eq (p E : M) :
      φ.Realize default (Fin.snoc (Fin.snoc ![P,R,L,w,β,z,H] p) E) ↔
        isSubset E H ∧ embeds E w ∧ groundDiagramOf P R L w β z p E := by
    simp only [φ,BoundedFormula.realize_inf,realize_isSubset,realize_embeds,
      realize_groundDiagramOf]
    rfl
  obtain ⟨F,hF,he⟩ := ground_uniformize D φ ![P,R,L,w,β,z,H] (by
    intro p hp
    obtain ⟨f,q,hq,hf,hp',hlist⟩ := hm p (hd p hp)
    obtain ⟨E,hsub,hsmall,he⟩ := hlist.diagram hh h.omega hf hs
    exact ⟨E,(eq p E).mpr ⟨hsub,hsmall,f,q,hq,hf,hp',he⟩⟩)
  simp only [eq] at he
  obtain ⟨U,hU,hu,rep⟩ := hF.representatives
    (fun p E h => ⟨(he p E h).1,(he p E h).2.1⟩) h hH
  refine ⟨U,⟨hU,fun p hp => ?_⟩,hu⟩
  obtain ⟨q,hq,E,hp',hq'⟩ := rep p hp
  exact ⟨q,hq,(he p E hp').2.2.common_prefix (he q E hq').2.2 h ht hh hr ho hl hβ⟩

theorem groundIndexSystem.chain_of_lists (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hl : groundLabeled T C K w κ L)
    (hm : ∀ β, belongs β κ → ∀ p, belongs p P → ∃ f q, graphAt R q p ∧ functionGraph f w P ∧
      graphAt f z p ∧ groundListMaster L R K f q β) : groundChainBound P R K :=
  h.chain_of_covers ht hh hr fun _ hd _ hβ =>
    h.cover_of_diagrams ht hh hr ho hl hβ hd.1 (hm _ hβ)

end Michael.Internal
