module

public import Michael.Forcing.GroundPairing
public import Michael.Forcing.GroundProduct
public import Michael.Forcing.GroundUniformize

/-!
# Countable unions with witnesses in the ground model

Collection and Choice select a graph of enumerations and a graph assigning
each member of the union to an index. Internal pairing then gives a single
injection into the ground model's natural numbers.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundUnionChoiceCode (G H J x p : M) : Prop :=
  ∃ i f y j, graphAt H x i ∧ graphAt G i f ∧ graphAt f x y ∧
    graphAt J i j ∧ pairCode p j y

def groundUnionChoiceCodeF (G H J x p : Fin n) : Code n :=
  let i := (Fin.last n).castSucc.castSucc.castSucc
  let f := (Fin.last (n+1)).castSucc.castSucc
  let y := (Fin.last (n+2)).castSucc
  let j := Fin.last (n+3)
  let G' := G.castSucc.castSucc.castSucc.castSucc
  let H' := H.castSucc.castSucc.castSucc.castSucc
  let J' := J.castSucc.castSucc.castSucc.castSucc
  let x' := x.castSucc.castSucc.castSucc.castSucc
  let p' := p.castSucc.castSucc.castSucc.castSucc
  exQ (exQ (exQ (exQ (graphAtF H' x' i ⊓ (graphAtF G' i f ⊓
    (graphAtF f x' y ⊓ (graphAtF J' i j ⊓ pairCodeF p' j y)))))))

theorem realize_groundUnionChoiceCode (G H J x p : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundUnionChoiceCodeF G H J x p).Realize e v ↔
      groundUnionChoiceCode (v G) (v H) (v J) (v x) (v p) := by
  simp only [groundUnionChoiceCodeF,groundUnionChoiceCode,exQ,BoundedFormula.realize_ex,
    BoundedFormula.realize_inf,realize_graphAt,realize_pairCode,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {I F D w W : M}

theorem embeds_indexed_union_product (hW : groundProduct W w w) (hi : embeds I w)
    (hF : functionOn F I)
    (hc : ∀ i, belongs i I → ∀ A, graphAt F i A → embeds A w)
    (hD : ∀ x, belongs x D → ∃ i, belongs i I ∧ ∃ A, graphAt F i A ∧ belongs x A) :
    embeds D W := by
  obtain ⟨J,hJ,hJi⟩ := hi
  obtain ⟨B,hF⟩ := hF
  obtain ⟨G,hG,hG'⟩ := ground_uniformize I
    (exQ (graphAtF 0 2 4 ⊓ injectiveGraphF 3 4 1)) ![F,w] (by
      intro i hi
      obtain ⟨A,_,hA,_⟩ := hF.2 i hi
      obtain ⟨f,hf⟩ := hc i hi A hA
      refine ⟨f,?_⟩
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_injectiveGraph]
      exact ⟨A,hA,hf⟩)
  have hg : ∀ i f, graphAt G i f → ∃ A, graphAt F i A ∧ injectiveGraph f A w := by
    intro i f hf
    have h := hG' i f hf
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_injectiveGraph] at h
    exact h
  obtain ⟨H,hH,hH'⟩ := ground_uniformize D
    (belongsF 3 0 ⊓ exQ (graphAtF 1 3 4 ⊓ belongsF 2 4)) ![I,F] (by
      intro x hx
      obtain ⟨i,hi,A,hA,hxA⟩ := hD x hx
      refine ⟨i,?_⟩
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_graphAt,realize_belongs]
      exact ⟨hi,A,hA,hxA⟩)
  have hh : ∀ x i, graphAt H x i → belongs i I ∧ ∃ A, graphAt F i A ∧ belongs x A := by
    intro x i hx
    have h := hH' x i hx
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_belongs] at h
    exact h
  obtain ⟨BG,hG⟩ := hG
  obtain ⟨BH,hH⟩ := hH
  have usable (x i f : M) (hx : graphAt H x i) (hf : graphAt G i f) :
      belongs i I ∧ ∃ A, injectiveGraph f A w ∧ belongs x A := by
    obtain ⟨hi,A,hA,hxA⟩ := hh x i hx
    obtain ⟨A',hA',hf⟩ := hg i f hf
    obtain rfl := hF.single hi hA' hA
    exact ⟨hi,_,hf,hxA⟩
  refine ground_injection D W (groundUnionChoiceCodeF 0 1 2 3 4) ![G,H,J]
    (groundUnionChoiceCode G H J)
    (fun _ _ => realize_groundUnionChoiceCode _ _ _ _ _ _ _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨i,_,hxi,hu⟩ := hH.2 x hx
    have hi := (hh x i hxi).1
    obtain ⟨f,_,hif,hv⟩ := hG.2 i hi
    obtain ⟨_,A,hf,hxA⟩ := usable x i f hxi hif
    obtain ⟨y,_,hxy,hw'⟩ := hf.1.2 x hxA
    obtain ⟨j,_,hij,hj'⟩ := hJ.2 i hi
    obtain ⟨p,hp⟩ := pairCode_exists j y
    refine ⟨p,⟨i,f,y,j,hxi,hif,hxy,hij,hp⟩,?_⟩
    rintro p' ⟨i',f',y',j',hxi',hif',hxy',hij',hp'⟩
    obtain rfl := hu i' hxi'
    obtain rfl := hv f' hif'
    obtain rfl := hw' y' hxy'
    obtain rfl := hj' j' hij'
    exact hp'.unique hp
  · rintro x _ p ⟨i,f,y,j,hxi,hif,hxy,hij,hp⟩
    obtain ⟨hi,A,hf,hxA⟩ := usable x i f hxi hif
    exact (hW p).mpr ⟨j,hJ.value hi hij,y,hf.1.value hxA hxy,hp⟩
  · rintro x _ x' _ p ⟨i,f,y,j,hxi,hif,hxy,hij,hp⟩
      ⟨i',f',y',j',hxi',hif',hxy',hij',hp'⟩
    obtain ⟨rfl,rfl⟩ := hp.inj hp'
    obtain rfl := hJi i i' _ ⟨hij,hij'⟩
    obtain ⟨hi,A,hf,hxA⟩ := usable x _ f hxi hif
    obtain rfl := hG.single hi hif' hif
    exact hf.2 x x' _ ⟨hxy,hxy'⟩


theorem embeds_indexed_union (hW : groundProduct W w w) (hWw : embeds W w)
    (hi : embeds I w) (hF : functionOn F I)
    (hc : ∀ i, belongs i I → ∀ A, graphAt F i A → embeds A w)
    (hD : ∀ x, belongs x D → ∃ i, belongs i I ∧ ∃ A, graphAt F i A ∧ belongs x A) :
    embeds D w :=
  (embeds_indexed_union_product hW hi hF hc hD).trans hWw

theorem embeds_indexed_union_omega (hw : omegaSet w) (hi : embeds I w)
    (hF : functionOn F I)
    (hc : ∀ i, belongs i I → ∀ A, graphAt F i A → embeds A w)
    (hD : ∀ x, belongs x D → ∃ i, belongs i I ∧ ∃ A, graphAt F i A ∧ belongs x A) :
    embeds D w := by
  obtain ⟨W,hW,_⟩ := ground_product w w
  exact embeds_indexed_union hW (embeds_pairs_omega hw (fun p hp => (hW p).mp hp))
    hi hF hc hD

end Michael.Internal
