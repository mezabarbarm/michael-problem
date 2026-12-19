module

public import Michael.Forcing.GroundRankOrder

/-!
# Squares of arbitrary infinite ground ordinals

This form is useful for chain-condition preservation at singular
cardinals. No regularity or cardinality assumption on X is needed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {X Y A D W R F p w : M}

theorem groundCollapse.initial (h : groundCollapse D R Y F) (hp : graphAt F p X)
    (hX : transitiveSet Y) (hW : ∀ q, graphAt R q p → belongs q W) : embeds X W := by
  have dom {q y : M} (e : graphAt F q y) : belongs q D :=
    (show functionOn F D from ⟨Y,h.onto.1⟩).domain e
  have hxy := h.onto.1.value (dom hp) hp
  refine ground_injection X W (graphAtF 0 2 1) ![F] (fun x q => graphAt F q x)
    (fun _ _ => realize_graphAt _ _ _ _ _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨q,_,he⟩ := h.onto.2 _ (hX X hxy x hx)
    exact ⟨q,he,fun q' he' => h.inj.2 _ _ _ ⟨he',he⟩⟩
  · intro x hx q he
    exact hW q ((h.order _ _ _ _ he hp).mpr hx)
  · intro x _ x' _ q he he'
    exact h.onto.1.single (dom he) he he'

theorem groundIndexSize.square (h : groundIndexSize X) (hd : groundProduct D X X) :
    embeds D X := by
  obtain ⟨W,hw,he⟩ := h.2
  have eq : D = W := (ground_product X X).unique hd hw
  exact eq.symm ▸ he

theorem groundIndexSize.transport_square (h : groundIndexSize A) (hd : groundProduct D X X)
    (ha : embeds X A) (hb : embeds A X) : embeds D X := by
  obtain ⟨W,hw,he⟩ := h.2
  exact ((hd.embeds hw ha ha).trans he).trans hb

private theorem square_step (hw : omegaSet w) (hX : ordinalSet X)
    (ih : ∀ x, belongs x X → isSubset w x → ∃ D, groundProduct D x x ∧ embeds D x)
    (hs : isSubset w X) : ∃ D, groundProduct D X X ∧ embeds D X := by
  obtain ⟨D,hd,_⟩ := ground_product X X
  obtain ⟨R,hr,hm⟩ := hd.rank_order hX
  obtain ⟨Y,F,h⟩ := hr.collapse
  have he : embeds D Y := ⟨F,h.inj⟩
  refine ⟨D,hd,?_⟩
  rcases ground_ordinal_compare h.ordinal hX with e | rfl | e
  · exact he.weaken (hX.1 _ e)
  · exact he
  obtain ⟨p,hp,hpx⟩ := h.onto.2 _ e
  obtain ⟨x,hx,hbound⟩ := hm p hp
  have good : ∃ A, groundIndexSize A ∧ embeds x A ∧ embeds A X := by
    rcases ground_ordinal_compare (hX.member hx) hw.ordinal with hwx | hwx | hwx
    · exact ⟨w,hw.indexSize,embeds.subset (hw.transitive x hwx),embeds.subset hs⟩
    · exact ⟨w,hw.indexSize,hwx.symm ▸ embeds.refl w,embeds.subset hs⟩
    · have sub : isSubset w x := (hX.member hx).1 _ hwx
      obtain ⟨a,b,ha,hb,hne⟩ := hw.two
      exact ⟨x,⟨⟨a,b,sub _ ha,sub _ hb,hne⟩,ih x hx sub⟩,
        embeds.refl x,embeds.subset (hX.1 x hx)⟩
  obtain ⟨A,hA,hxA,hAX⟩ := good
  obtain ⟨B,hB⟩ := ground_successor x
  have hBA : embeds B A := hA.adjoin hxA (fun y hy => (hB y).mp hy)
  obtain ⟨V,hv,_⟩ := ground_product B B
  have hXV : embeds X V := by
    apply h.initial hpx h.ordinal.1
    intro q hq
    obtain ⟨a,b,hpair,ha,hb⟩ := hbound q hq
    exact (hv q).mpr ⟨a,(hB a).mpr ha,b,(hB b).mpr hb,hpair⟩
  obtain ⟨W,hW,hWA⟩ := hA.2
  have hXA := (hXV.trans (hv.embeds hW hBA hBA)).trans hWA
  exact hA.transport_square hd hXA hAX

/-- Internal pairing on every infinite ordinal including singular ones. -/
theorem ordinalSet.indexSize (hX : ordinalSet X) (hw : omegaSet w) (hs : isSubset w X) :
    groundIndexSize X := by
  obtain ⟨a,b,ha,hb,hne⟩ := hw.two
  refine ⟨⟨a,b,hs _ ha,hs _ hb,hne⟩,?_⟩
  let φ : Code 2 := impQ (isSubsetF 0 1)
    (exQ (groundProductF 2 1 1 ⊓ embedsF 2 1))
  have ih := ground_ordinal_induction φ ![w]
  simp only [φ,impQ,exQ,BoundedFormula.realize_imp,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_isSubset,realize_groundProduct,realize_embeds] at ih
  exact ih (fun _ hx => square_step hw hx) X hX hs

/-- The regularity of the successor of an infinite ordinal follows
without CH, by applying the general product bound. -/
theorem groundHartogs.regular_of_infinite (h : groundHartogs X Y)
    (hX : ordinalSet X) (hw : omegaSet w) (hs : isSubset w X) :
    groundRegularCardinal Y :=
  h.regular (hX.indexSize hw hs)

end Michael.Internal
