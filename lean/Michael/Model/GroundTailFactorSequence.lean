module

public import Michael.Model.GroundTailFactorPrefixes

/-!
# Simultaneous realization of a new coherent sequence in the actual tail

The sequence and its countability witness live in M[G]. Its entries are
old conditions, but they need agree only on overlapping *tail* coordinates.
No common initial segment below γ is required. The restriction of the
ground witness at every cut has exactly the prescribed separative value.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L c π a s d : M} {G H : Set M}
variable {hg : GroundGeneric P R G} {ho : forcingOrder P R b}
variable {Q Z : hg.Extension ho.preorder}

variable {T C γ β δ w κ K X Y t W₀ I q : M}

/-- Old countably supported histories are still histories in the
extension, using the checked alphabet, not a recomputed alphabet. -/
theorem GroundGeneric.embed_history (hg : GroundGeneric P R G) (ho : forcingOrder P R b)
    (hq : groundHistory q β C w) :
    groundHistory (hg.embed ho q) (hg.embed ho β) (hg.embed ho C) (hg.embed ho w) := by
  let _ := hg.zfc ho
  obtain ⟨⟨⟨B,hq⟩,hletter⟩,D,hD,f,hf⟩ := hq
  refine ⟨⟨⟨_,hg.embed_function ho hq⟩,?_⟩,hg.embed ho D,?_,_,hg.embed_injection ho hf⟩
  · intro i x hx
    obtain ⟨j,y,hjy,rfl,rfl⟩ := (hg.graph_embed_iff ho _ _ _).mp hx
    obtain ⟨U,hU,hy⟩ := hletter _ _ hjy
    exact ⟨_,(hg.embed_graph ho _ _ _).mpr hU,(hg.embed_mem ho _ _).mpr hy⟩
  · intro i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := (hg.belongs_embed_iff ho _ _).mp hi
      obtain ⟨hjβ,x,hx,hne⟩ := (hD j).mp hj
      refine ⟨(hg.embed_mem ho _ _).mpr hjβ,_,(hg.embed_graph ho _ _ _).mpr hx,?_⟩
      exact fun he => hne (fun y hy => he _ ((hg.embed_mem ho _ _).mpr hy))
    · rintro ⟨hi,x,hx,hn⟩
      obtain ⟨j,y,hjy,rfl,rfl⟩ := (hg.graph_embed_iff ho _ _ _).mp hx
      exact (hg.embed_mem ho _ _).mpr ((hD _).mpr ⟨(hg.embed_mem ho _ _).mp hi,
        y,hjy,fun he => hn (hg.embed_empty ho he)⟩)

variable [Countable M]

/-- The index set J and the graph F need **not** be checks. If the
indicated old entries are active at their cuts, they have the displayed
two separative comparisons to the corresponding projections of q. -/
theorem groundSumIteration.realize_tail_sequence (h : groundSumIteration w K κ C T X Y t)
    (hs : groundIndexSystem w W₀ K κ I C)
    (hγl : groundLayer T C w γ P R) (hγ : ordinalSet γ)
    (hγδ : isSubset γ δ) (hδκ : isSubset δ κ)
    (hg : GroundGeneric P R G) (ho : forcingOrder P R b) (hm : groundMasterSupply P R w)
    {F J : hg.Extension ho.preorder} (hj : embeds J (hg.embed ho w))
    (hd : unionSet (hg.embed ho δ) J) (hF : functionOn F J)
    (hold : ∀ i u, graphAt F i u → ∃ β s, i = hg.embed ho β ∧ u = hg.embed ho s ∧
      groundHistory s β C w)
    (hcoh : ∀ β s ζ d, graphAt F (hg.embed ho β) (hg.embed ho s) →
      graphAt F (hg.embed ho ζ) (hg.embed ho d) →
      ∀ j x y, ¬belongs j γ → graphAt s j x → graphAt d j y → x = y) :
    ∃ q c, groundHistory q δ C w ∧ groundRestriction c q γ ∧ c ∈ G ∧
      ∀ β S L π, isSubset γ β → groundLayer T C w β S L →
        groundHistoryProjection π S P γ →
        ∀ Q Z, GroundFactor hg ho π S L Q Z →
          ∀ s, graphAt F (hg.embed ho β) (hg.embed ho s) → belongs (hg.embed ho s) Q →
            ∃ r, groundRestriction r q β ∧ belongs (hg.embed ho r) Q ∧
              (∀ u, graphAt Z u (hg.embed ho r) → groundCompatible Z u (hg.embed ho s)) ∧
              (∀ u, graphAt Z u (hg.embed ho s) → groundCompatible Z u (hg.embed ho r)) := by
  let _ := hg.zfc ho
  have hist (i u) (hi : graphAt F i u) :
      groundHistory u i (hg.embed ho C) (hg.embed ho w) := by
    obtain ⟨β,s,rfl,rfl,hβ⟩ := hold i u hi
    exact hg.embed_history ho hβ
  let φ : Code 3 := exQ (exQ (graphAtF 0 3 4 ⊓ graphAtF 4 1 2))
  obtain ⟨f,hf,he⟩ := ground_uniformize (hg.embed ho δ) φ ![F] (by
    intro j hj
    obtain ⟨i,hi,hji⟩ := (hd j).mp hj
    obtain ⟨u,hu,_⟩ := hF.entry hi
    obtain ⟨x,hx,_⟩ := (hist i u hu).1.1.entry hji
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
    exact ⟨x,i,u,hu,hx⟩)
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at he
  change ∀ j x, graphAt f j x → ∃ i u, graphAt F i u ∧ graphAt u j x at he
  have hhist : groundHistory f (hg.embed ho δ) (hg.embed ho C) (hg.embed ho w) := by
    refine ⟨⟨hf,?_⟩,groundSmallSupport.of_cover (hg.embed_omega ho hs.omega) hj hF hist ?_⟩
    · intro j x hx
      obtain ⟨i,u,hu,hx⟩ := he j x hx
      exact (hist i u hu).1.2 _ _ hx
    · rintro j _ ⟨x,hx,hn⟩
      obtain ⟨i,u,hu,hx⟩ := he j x hx
      exact ⟨i,u,hu,x,hx,hn⟩
  obtain ⟨q,c,hq,hcq,hc,hprefix⟩ := h.realize_tail_prefixes hs hγl hγ hγδ hδκ hg ho hm hhist
  refine ⟨q,c,hq,hcq,hc,?_⟩
  intro β S L π hγβ hl hπ Q Z k s hFs hsQ
  have hβδ : isSubset β δ := fun j hj => (hg.embed_mem ho _ _).mp
    ((hd _).mpr ⟨_,hF.domain hFs,(hg.embed_mem ho _ _).mpr hj⟩)
  obtain ⟨r,hr,_⟩ := hq.1.1.restrict hβδ
  obtain ⟨hrQ,hmatch⟩ := hprefix β S L π hγβ hβδ hl hπ Q Z k r hr
  refine ⟨r,hr,hrQ,hmatch s hsQ ?_⟩
  intro j x hj hx
  have hsS := (show functionOn π S from ⟨P,hπ.1⟩).domain (k.active.mp hsQ).choose_spec.2
  have hjδ := hβδ _ (((hl.1 _).mp hsS).1.1.domain hx)
  obtain ⟨y,hy,_⟩ := hf.entry ((hg.embed_mem ho _ _).mpr hjδ)
  obtain ⟨i,u,hu,huy⟩ := he _ _ hy
  obtain ⟨ζ,d,rfl,rfl,_⟩ := hold i u hu
  obtain ⟨l,z,hdz,e,rfl⟩ := (hg.graph_embed_iff ho d _ _).mp huy
  obtain rfl := hg.embed_injective ho e
  obtain rfl := hcoh β s ζ d hFs hu j x z hj hx hdz
  exact hy

end Michael.Internal
