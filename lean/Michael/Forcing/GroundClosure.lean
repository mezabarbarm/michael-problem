module

public import Michael.Forcing.GroundIndexSystem

/-!
# Closure points of uncountable cofinality inside a model

For an internal map F from omega two into itself, bounded recursion
builds an increasing sequence of length omega one. At each step the
next value bounds the images of all the ordinals below earlier values.
Its union is closed under F and bounds all its countable subsets.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w K κ F A B i G δ : M}

/-- The internal counterpart of CountableBoundsBelow. -/
def groundCountableBounds (w δ : M) : Prop :=
  ∀ A, isSubset A δ → embeds A w → ∃ b, belongs b δ ∧ isSubset A b

def groundCountableBoundsF (w δ : Fin n) : Code n :=
  let a := Fin.last n
  let b := Fin.last (n+1)
  allQ (impQ (isSubsetF a δ.castSucc) (impQ (embedsF a w.castSucc)
    (exQ (belongsF b δ.castSucc.castSucc ⊓ isSubsetF a.castSucc b))))

theorem realize_groundCountableBounds (w δ : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundCountableBoundsF w δ).Realize a v ↔ groundCountableBounds (v w) (v δ) := by
  simp only [groundCountableBoundsF,groundCountableBounds,allQ,exQ,impQ,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,realize_belongs,realize_isSubset,realize_embeds,
    Fin.snoc_castSucc,Fin.snoc_last]

def groundClosureBound (F G y : M) : Prop :=
  ∀ i x, graphAt G i x → belongs x y ∧
    ∀ j z, belongs j x → graphAt F j z → belongs z y

def groundClosureBoundF (F G y : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc
  let r := fun k : Fin (n+2) => k.castSucc.castSucc
  let i := (Fin.last n).castSucc
  let x := Fin.last (n+1)
  let j := (Fin.last (n+2)).castSucc
  let z := Fin.last (n+3)
  allQ (allQ (impQ (graphAtF (l G) i x) (belongsF x (l y) ⊓
    allQ (allQ (impQ (belongsF j (r x)) (impQ (graphAtF (r (l F)) j z)
      (belongsF z (r (l y)))))))))

theorem realize_groundClosureBound (F G y : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundClosureBoundF F G y).Realize a v ↔ groundClosureBound (v F) (v G) (v y) := by
  simp only [groundClosureBoundF,groundClosureBound,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_belongs,realize_graphAt,
    Fin.snoc_castSucc,Fin.snoc_last]

variable [M ⊨ ZFC.theory]

theorem functionOn.bounded_by (hf : functionOn F A)
    (hb : ∀ i y, graphAt F i y → belongs y B) : functionGraph F A B := by
  obtain ⟨Y,hy,_⟩ := hf.range
  apply (hf.onto hy).1.widen
  intro y h
  obtain ⟨i,hi⟩ := (hy y).mp h
  exact hb i y hi

theorem functionGraph.bound_domain (hf : functionGraph F A B) (hi : isSubset i A) :
    ∃ g, functionGraph g i B ∧ ∀ j, belongs j i → ∀ y, graphAt g j y ↔ graphAt F j y := by
  obtain ⟨g,hg,hs⟩ := ground_graph_restrict F i B (by
    intro j hj
    obtain ⟨y,hy,hjy,_⟩ := hf.2 j (hi j hj)
    exact ⟨y,hy,hjy⟩) (fun j hj _ _ => hf.single (hi j hj))
  refine ⟨g,hg,fun j hj y => ⟨fun h => h.mono hs,fun h => ?_⟩⟩
  obtain ⟨x,_,hx,_⟩ := hg.2 j hj
  exact (hf.single (hi j hj) (hx.mono hs) h) ▸ hx

theorem groundHartogs.closure_bound (hκ : groundHartogs K κ) (hK : groundIndexSize K)
    (hi : embeds i K) (hf : functionGraph F κ κ) (hg : functionGraph G i κ) :
    ∃ y, belongs y κ ∧ groundClosureBound F G y := by
  obtain ⟨b,hb,hb'⟩ := hκ.bounded hK hi hg
  obtain ⟨g,hg',he⟩ := hf.bound_domain (hκ.cardinal.1.1 _ hb)
  obtain ⟨c,hc,hc'⟩ := hκ.bounded hK (hκ.small b hb) hg'
  have top : ∃ y, belongs y κ ∧ isSubset b y ∧ isSubset c y := by
    rcases ground_ordinal_compare (hκ.cardinal.1.member hb) (hκ.cardinal.1.member hc) with h|rfl|h
    · exact ⟨c,hc,hκ.cardinal.1.2 _ hc _ h,fun _ h => h⟩
    · exact ⟨b,hb,fun _ h => h,fun _ h => h⟩
    · exact ⟨b,hb,fun _ h => h,hκ.cardinal.1.2 _ hb _ h⟩
  obtain ⟨y,hy,hby,hcy⟩ := top
  refine ⟨y,hy,fun j x hx => ⟨hby _ (hb' j x hx),fun k z hk hz => ?_⟩⟩
  exact hcy _ (hc' k z ((he k (hκ.cardinal.1.2 _ hb _ (hb' j x hx) _ hk) z).mpr hz))

/-- The increasing sequence is an internal graph, obtained by always
taking the least ordinal satisfying the closure bound. -/
theorem groundHartogs.closure_sequence (hκ : groundHartogs K κ) (hK : groundIndexSize K)
    (hko : ordinalSet K) (hf : functionGraph F κ κ) :
    ∃ G, functionGraph G K κ ∧ ∀ i j x y, belongs i j → graphAt G i x → graphAt G j y →
      belongs x y ∧ ∀ k z, belongs k x → graphAt F k z → belongs z y := by
  let φ : Code 4 := groundClosureBoundF 0 2 3 ⊓
    allQ (impQ (belongsF 4 3) (notQ (groundClosureBoundF 0 2 4)))
  have eq (j g y : M) : groundStep φ ![F] j g y ↔
      groundClosureBound F g y ∧ ∀ z, belongs z y → ¬groundClosureBound F g z := by
    simp only [groundStep,φ,allQ,impQ,notQ,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,BoundedFormula.realize_not,BoundedFormula.realize_inf,
      realize_groundClosureBound,realize_belongs]
    rfl
  have total (j : M) (hj : belongs j K) (g : M) (hg : functionGraph g j κ) :
      ∃! y, belongs y κ ∧ groundStep φ ![F] j g y := by
    simp only [eq]
    obtain ⟨D,hD⟩ := ground_separate κ (groundClosureBoundF 0 1 2) ![F,g]
    have hd (y : M) : belongs y D ↔ belongs y κ ∧ groundClosureBound F g y := by
      simp only [hD,realize_groundClosureBound]
      rfl
    obtain ⟨b,hb⟩ := hκ.closure_bound hK (embeds.subset (hko.1 _ hj)) hf hg
    obtain ⟨y,hy,hmin⟩ := ground_minimal (show ∃ y, belongs y D from ⟨b,(hd b).mpr hb⟩)
    obtain ⟨hyκ,hbound⟩ := (hd y).mp hy
    have hl (z) (hz : belongs z y) (h : groundClosureBound F g z) :=
      hmin z hz ((hd z).mpr ⟨hκ.cardinal.1.1 _ hyκ _ hz,h⟩)
    refine ⟨y,⟨hyκ,hbound,hl⟩,?_⟩
    rintro z ⟨hz,hz',hzmin⟩
    rcases ground_ordinal_compare (hκ.cardinal.1.member hz) (hκ.cardinal.1.member hyκ) with h|h|h
    · exact (hl z h hz').elim
    · exact h
    · exact (hzmin y h hbound).elim
  obtain ⟨G,hG,_⟩ := ground_bounded_recursion K κ hko.1 φ ![F] total
  refine ⟨G,hG.1,fun i j x y hij hix hjy => ?_⟩
  obtain ⟨g,hg,hsub,he⟩ := hG.2 j y hjy
  obtain ⟨z,_,hz,_⟩ := hg.2 i hij
  obtain rfl := (show functionOn G K from ⟨κ,hG.1⟩).single hix (hz.mono hsub)
  exact ((eq j g y).mp he).1 i x hz

/-- The closed point works with any internal function graph, with no
regularity or monotonicity requirement on that function. -/
theorem groundHartogs.closed_point (hκ : groundHartogs K κ) (hK : groundIndexSize K)
    (hk : groundHartogs w K) (hw : omegaSet w) (hf : functionGraph F κ κ) :
    ∃ δ, belongs δ κ ∧ groundCountableBounds w δ ∧
      ∀ i y, belongs i δ → graphAt F i y → belongs y δ := by
  obtain ⟨G,hG,he⟩ := hκ.closure_sequence hK hk.cardinal.1 hf
  have hg : functionOn G K := ⟨κ,hG⟩
  obtain ⟨Y,hy,_⟩ := hg.range
  obtain ⟨δ,hδ⟩ := ground_union Y
  have mem (x : M) : belongs x δ ↔ ∃ i, belongs i K ∧ ∃ y, graphAt G i y ∧ belongs x y := by
    refine (hδ x).trans ⟨?_,?_⟩
    · rintro ⟨y,hy',hx⟩
      obtain ⟨i,hi⟩ := (hy y).mp hy'
      exact ⟨i,hg.domain hi,y,hi,hx⟩
    · rintro ⟨i,_,y,hi,hx⟩
      exact ⟨y,(hy y).mpr ⟨i,hi⟩,hx⟩
  have next (i) (hi : belongs i K) (y) (hiy : graphAt G i y) :
      belongs y δ ∧ ∀ x z, belongs x y → graphAt F x z → belongs z δ := by
    obtain ⟨j,hj⟩ := ground_successor i
    have hjK := hk.limit hw.indexSize hi hj
    obtain ⟨u,_,hju,_⟩ := hG.2 j hjK
    have h := he i j y u ((hj i).mpr (.inr rfl)) hiy hju
    exact ⟨(mem y).mpr ⟨j,hjK,u,hju,h.1⟩,fun x z hx hz =>
      (mem z).mpr ⟨j,hjK,u,hju,h.2 x z hx hz⟩⟩
  obtain ⟨b,hb,hb'⟩ := hκ.bounded hK (embeds.refl K) hG
  have hsub : isSubset δ b := by
    intro x hx
    obtain ⟨i,_,y,hi,hxy⟩ := (mem x).mp hx
    exact hκ.cardinal.1.2 _ hb _ (hb' i y hi) _ hxy
  have ord : ordinalSet δ := by
    constructor
    · intro x hx z hz
      obtain ⟨i,hi,y,hiy,hxy⟩ := (mem x).mp hx
      exact (mem z).mpr ⟨i,hi,y,hiy,hκ.cardinal.1.2 _ (hG.value hi hiy) _ hxy _ hz⟩
    · exact fun x hx => hκ.cardinal.1.2 _ (hκ.cardinal.1.1 _ hb _ (hsub x hx))
  refine ⟨δ,(hκ.mem_iff ord).mpr ((hκ.small _ hb).of_subset hsub),?_,?_⟩
  · intro A hA ha
    let φ : Code 4 := belongsF 3 0 ⊓ exQ (graphAtF 1 3 4 ⊓ belongsF 2 4)
    have eq (x i : M) : φ.Realize default (Fin.snoc (Fin.snoc ![K,G] x) i) ↔
        belongs i K ∧ ∃ y, graphAt G i y ∧ belongs x y := by
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_belongs]
      rfl
    obtain ⟨W,hW,hW'⟩ := ground_uniformize A φ ![K,G] (by
      intro x hx
      simp only [eq]
      exact (mem x).mp (hA x hx))
    simp only [eq] at hW'
    obtain ⟨j,hj,hj'⟩ := hk.bounded hw.indexSize ha (hW.bounded_by (fun x i h => (hW' x i h).1))
    obtain ⟨u,huK,hju,_⟩ := hG.2 j hj
    refine ⟨u,(next j hj u hju).1,fun x hx => ?_⟩
    obtain ⟨i,hi,_⟩ := hW.entry hx
    obtain ⟨y,hiy,hxy⟩ := (hW' x i hi).2
    exact hκ.cardinal.1.2 _ huK _ (he i j y u (hj' x i hi) hiy hju).1 _ hxy
  · intro x z hx hz
    obtain ⟨i,hi,y,hiy,hxy⟩ := (mem x).mp hx
    exact (next i hi y hiy).2 x z hxy hz

end Michael.Internal
