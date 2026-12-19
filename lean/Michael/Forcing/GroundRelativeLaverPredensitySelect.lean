module

public import Michael.Forcing.GroundRelativeLaverPredensityLink

/-!
# A persistent selector respecting local tags

The set of labels is the range of the given request. The request itself
is only dense below p. For the global last clause of groundThread we
admit arbitrary active labels off the cone of p, but only at conditions
incompatible with p. This preserves the tag at every decision below p.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {F : M}

theorem groundLocalRequest.thread (h : groundLocalRequest R S π U p F)
    (ho : preorderOn P R) :
    ∃ W V, (∀ x, belongs x W ↔ ∃ a, graphAt F a x) ∧
      isSubset W S ∧ isSubset W U ∧ groundProjectedPredense R π W p ∧
      groundThread P R π W V ∧ ∀ a x, graphAt R a p → graphAt V a x →
        ∃ c, graphAt R a c ∧ graphAt F c x := by
  obtain ⟨W,hW⟩ := ground_separate S (exQ (graphAtF 0 2 1)) ![F]
  simp only [exQ,BoundedFormula.realize_ex,realize_graphAt] at hW
  have hw : ∀ x, belongs x W ↔ ∃ a, graphAt F a x := by
    intro x
    refine ⟨fun hx => ((hW x).mp hx).2,?_⟩
    rintro ⟨a,hax⟩
    exact (hW x).mpr ⟨(h.1 a x hax).2.1,a,hax⟩
  let ψ : Code 7 := belongsF 6 0 ⊓
    (graphAtF 1 5 6 ⊔ (notQ (groundCompatibleF 2 5 3) ⊓
      exQ (graphAtF 4 6 7 ⊓ graphAtF 2 5 7)))
  let v : Fin 5 → M := ![W,F,R,p,π]
  let test (a x : M) := belongs x W ∧
    (graphAt F a x ∨ (¬ groundCompatible R a p ∧ ∃ c, graphAt π x c ∧ graphAt R a c))
  have eq (a x) : ψ.Realize default (Fin.snoc (Fin.snoc v a) x) ↔ test a x := by
    simp only [ψ,exQ,notQ,BoundedFormula.realize_inf,BoundedFormula.realize_sup,
      BoundedFormula.realize_not,BoundedFormula.realize_ex,realize_belongs,realize_graphAt,
      realize_groundCompatible]
    rfl
  obtain ⟨D,hD⟩ := ground_separate P (exQ ψ) v
  simp only [exQ,BoundedFormula.realize_ex,eq] at hD
  obtain ⟨H,hH,hchoose⟩ := ground_uniformize D ψ v (by
    intro a ha
    simp only [eq]
    exact ((hD a).mp ha).2)
  simp only [eq] at hchoose
  obtain ⟨B,hB⟩ := ground_wellOrder D
  obtain ⟨V,hV⟩ := ground_graph P W (exQ (groundSelectsF 0 1 2 4 6 ⊓ graphAtF 3 6 5)) ![R,D,B,H]
  have hz (z) : belongs z V ↔ ∃ a, belongs a P ∧ ∃ x, belongs x W ∧
      (∃ c, groundSelects R D B a c ∧ graphAt H c x) ∧ pairCode z a x := by
    simp only [hV,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_groundSelects,realize_graphAt]
    rfl
  have he (a x) : graphAt V a x ↔ ∃ c, groundSelects R D B a c ∧ graphAt H c x := by
    obtain ⟨z,e⟩ := pairCode_exists a x
    rw [graphAt_iff e,hz]
    constructor
    · rintro ⟨a',_,x',_,h',e'⟩
      obtain ⟨rfl,rfl⟩ := e.inj e'
      exact h'
    · rintro ⟨c,hc,hx⟩
      exact ⟨a,(ho.2.1 _ _ hc.2.1).1,x,(hchoose _ _ hx).1,⟨c,hc,hx⟩,e⟩
  refine ⟨W,V,hw,fun x hx => ((hW x).mp hx).1,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,hax⟩ := (hw x).mp hx
    exact (h.1 a x hax).1
  · intro a hap
    obtain ⟨d,x,hda,hdx⟩ := h.2 a hap
    obtain ⟨c,hxc,hdc⟩ := (h.1 d x hdx).2.2
    exact ⟨x,(hw x).mpr ⟨d,hdx⟩,c,hxc,d,hda,hdc⟩
  · intro z h'
    obtain ⟨a,ha,x,hx,_,hp⟩ := (hz z).mp h'
    exact ⟨a,ha,x,hx,hp⟩
  · intro a x hax
    obtain ⟨c,hc,hcx⟩ := (he a x).mp hax
    have ht := (hchoose _ _ hcx).2.elim (fun h' => (h.1 c x h').2.2) And.right
    obtain ⟨d,hxd,hcd⟩ := ht
    exact ⟨d,hxd,ho.2.2 _ _ _ hc.2.1 hcd⟩
  · intro a x d hax hda
    obtain ⟨c,hc,hcx⟩ := (he a x).mp hax
    refine (he d x).mpr ⟨c,⟨hc.1,ho.2.2 _ _ _ hda hc.2.1,?_⟩,hcx⟩
    rintro j hj ⟨s,hsd,hsj⟩
    exact hc.2.2 j hj ⟨s,ho.2.2 _ _ _ hsd hda,hsj⟩
  · intro a x d y hax hdy had
    obtain ⟨c,hc,hx⟩ := (he a x).mp hax
    obtain ⟨e,he',hy⟩ := (he d y).mp hdy
    obtain rfl := hc.agree he' ho hB had
    exact hH.single hx hy
  · intro a x c hx hxc hac
    have hcomp : ∃ i, belongs i D ∧ groundCompatible R a i := by
      by_cases hap : groundCompatible R a p
      · obtain ⟨d,hda,hdp⟩ := hap
        obtain ⟨e,y,hed,hey⟩ := h.2 d hdp
        have hp := (ho.2.1 _ _ hed).1
        exact ⟨e,(hD e).mpr ⟨hp,y,(hw y).mpr ⟨e,hey⟩,.inl hey⟩,
          e,ho.2.2 _ _ _ hed hda,ho.1 e hp⟩
      · obtain ⟨d,hda,hdc⟩ := hac
        have hdp : ¬groundCompatible R d p := by
          rintro ⟨e,hed,hep⟩
          exact hap ⟨e,ho.2.2 _ _ _ hed hda,hep⟩
        have hp := (ho.2.1 _ _ hda).1
        exact ⟨d,(hD d).mpr ⟨hp,x,hx,.inr ⟨hdp,c,hxc,hdc⟩⟩,d,hda,ho.1 d hp⟩
    obtain ⟨d,hda,e,he'⟩ := groundSelects.refine ho hB hcomp
    obtain ⟨y,hy,_⟩ := hH.entry he'.1
    exact ⟨d,y,hda,(he d y).mpr ⟨e,he',hy⟩⟩
  · intro a x hap hax
    obtain ⟨c,hc,hcx⟩ := (he a x).mp hax
    exact ⟨c,hc.2.1,(hchoose c x hcx).2.resolve_right (fun e => e.1 ⟨a,hc.2.1,hap⟩)⟩

end Michael.Internal
