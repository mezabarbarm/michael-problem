module

public import Michael.Forcing.GroundRelativeLaverPredensityRequest

/-!
# Tagged predensity passes through intermediate stages

Project each requested label to the intermediate forcing. Retain the
original tag on this projection. The first step yields a dense set of
prefixes admitting some witness to that tag, which itself defines the
request at the second step. No uniformization inside the hull is assumed.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R b S L π A Q Z m p s U W B w : M}

variable {σ τ F : M}

theorem groundLocalRequest.relation {n : ℕ} (P S : M) (φ : Code (n+2)) (v : Fin n → M) :
    ∃ F, ∀ a x, graphAt F a x ↔ belongs a P ∧ belongs x S ∧
      φ.Realize default (Fin.snoc (Fin.snoc v a) x) := by
  obtain ⟨F,hF⟩ := ground_graph P S φ v
  refine ⟨F,fun a x => ?_⟩
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨_,ha,_,hx,hφ,he'⟩ := (hF z).mp hz
    obtain ⟨rfl,rfl⟩ := he.inj he'
    exact ⟨ha,hx,hφ⟩
  · rintro ⟨ha,hx,hφ⟩
    obtain ⟨z,he⟩ := pairCode_exists a x
    exact ⟨z,(hF z).mpr ⟨a,ha,x,hx,hφ,he⟩,he⟩

theorem groundLocalAdvance.hit
    (h : groundLocalAdvance P R S L π U) (ho : preorderOn P R)
    (hp : belongs p P) (hm : groundMasterOn P R U p)
    (hws : isSubset W S) (hwu : isSubset W U) (hd : groundProjectedPredense R π W p) :
    ∃ s, graphAt π s p ∧ groundMasterOn S L U s ∧ groundHitBelow L W s := by
  obtain ⟨F,hF⟩ := groundLocalRequest.relation P W
    (exQ (graphAtF 0 3 4 ⊓ graphAtF 1 2 4)) ![π,R]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hF
  have hf : ∀ a x, graphAt F a x ↔ belongs a P ∧ belongs x W ∧
      ∃ c, graphAt π x c ∧ graphAt R a c := hF
  obtain ⟨s,hsp,hs,hr⟩ := h p hp hm F (by
    constructor
    · intro a x hax
      obtain ⟨_,hx,he⟩ := (hf a x).mp hax
      exact ⟨hwu _ hx,hws _ hx,he⟩
    · intro a hap
      obtain ⟨x,hx,c,hxc,d,hda,hdc⟩ := hd a hap
      exact ⟨d,x,hda,(hf d x).mpr ⟨(ho.2.1 _ _ hda).1,hx,c,hxc,hdc⟩⟩)
  refine ⟨s,hsp,hs,fun r hrs => ?_⟩
  obtain ⟨z,_,d,x,hzr,_,_,hdx,hzx⟩ := hr r hrs
  exact ⟨x,((hf d x).mp hdx).2.1,z,hzr,hzx⟩

theorem groundLocalAdvance.comp
    (h₁ : groundLocalAdvance P R Q Z π U) (h₂ : groundLocalAdvance Q Z S L σ U)
    (ho : preorderOn P R) (hz : preorderOn Q Z)
    (hπ : GroundProjection π Q Z P R) (hσ : GroundProjection σ S L Q Z)
    (hc : ∀ x y a, graphAt σ x y → graphAt π y a → graphAt τ x a)
    (hc' : ∀ x y a, graphAt σ x y → graphAt τ x a → graphAt π y a)
    (hu : ∀ x y, belongs x U → graphAt σ x y → belongs y U) :
    groundLocalAdvance P R S L τ U := by
  intro p hp hm F hf
  obtain ⟨D,hD⟩ := groundLocalRequest.relation P Q
    (exQ (graphAtF 0 2 4 ⊓ graphAtF 1 4 3)) ![F,σ]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hD
  have hd : ∀ a y, graphAt D a y ↔ belongs a P ∧ belongs y Q ∧
      ∃ x, graphAt F a x ∧ graphAt σ x y := hD
  obtain ⟨q,hqp,hq,hfirst⟩ := h₁ p hp hm D (by
    constructor
    · intro a y hay
      obtain ⟨_,hy,x,hax,hxy⟩ := (hd a y).mp hay
      obtain ⟨hxu,_,c,hxc,hac⟩ := hf.1 a x hax
      exact ⟨hu x y hxu hxy,hy,c,hc' x y c hxy hxc,hac⟩
    · intro a hap
      obtain ⟨d,x,hda,hdx⟩ := hf.2 a hap
      obtain ⟨y,hy,hxy,_⟩ := hσ.graph.2 x (hf.1 d x hdx).2.1
      exact ⟨d,y,hda,(hd d y).mpr ⟨(ho.2.1 _ _ hda).1,hy,x,hdx,hxy⟩⟩)
  obtain ⟨E,hE⟩ := groundLocalRequest.relation Q S
    (exQ (graphAtF 0 6 7 ⊓ graphAtF 1 5 7) ⊓
     exQ (graphAtF 2 5 7 ⊓ exQ (graphAtF 3 7 8 ⊓ graphAtF 4 8 6))) ![σ,Z,π,R,F]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hE
  have he : ∀ d x, graphAt E d x ↔ belongs d Q ∧ belongs x S ∧
      (∃ y, graphAt σ x y ∧ graphAt Z d y) ∧
      ∃ a, graphAt π d a ∧ ∃ c, graphAt R a c ∧ graphAt F c x := hE
  obtain ⟨s,hsq,hs,hsecond⟩ := h₂ q ((show functionOn π Q from ⟨P,hπ.graph⟩).domain hqp) hq E (by
    constructor
    · intro d x hdx
      obtain ⟨_,hx,hy,_,_,c,_,hcx⟩ := (he d x).mp hdx
      exact ⟨(hf.1 c x hcx).1,hx,hy⟩
    · intro t htq
      obtain ⟨d,a,c,y,hdt,hda,hac,hcy,hdy⟩ := hfirst t htq
      obtain ⟨_,_,x,hcx,hxy⟩ := (hd c y).mp hcy
      exact ⟨d,x,hdt,(he d x).mpr
        ⟨(hz.2.1 _ _ hdt).1,(hf.1 c x hcx).2.1,⟨y,hxy,hdy⟩,a,hda,c,hac,hcx⟩⟩)
  refine ⟨s,hc s q p hsq hqp,hs,fun r hrs => ?_⟩
  obtain ⟨z,t,d,x,hzr,hzt,htd,hdx,hzx⟩ := hsecond r hrs
  obtain ⟨_,_,_,a,hda,c,hac,hcx⟩ := (he d x).mp hdx
  obtain ⟨e,_,hte,_⟩ := hπ.graph.2 t (hz.2.1 _ _ htd).1
  exact ⟨z,e,c,x,hzr,hc z t e hzt hte,ho.2.2 _ _ _ (hπ.mono hte hda htd) hac,hcx,hzx⟩

end Michael.Internal
