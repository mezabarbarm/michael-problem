module

public import Michael.Forcing.GroundClosedDecisions

/-! # Simultaneously enforcing the operations indexed by a parameter set -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {H I A w t s F : M}

def groundOpLast (w H t s F : M) : Prop :=
  ∃ i j a, belongs i w ∧ isSuccessor i j ∧ functionOn t j ∧
    groundRestriction s t i ∧ graphAt t i a ∧ graphAt H a F

def groundOpLastF (w H t s F : Fin n) : Code n :=
  let l := fun k : Fin n => k.castSucc.castSucc.castSucc
  let i := (Fin.last n).castSucc.castSucc
  let j := (Fin.last (n+1)).castSucc
  let a := Fin.last (n+2)
  exQ (exQ (exQ (belongsF i (l w) ⊓ (isSuccessorF i j ⊓ (functionOnF (l t) j ⊓
    (groundRestrictionF (l s) (l t) i ⊓ (graphAtF (l t) i a ⊓ graphAtF (l H) a (l F))))))))

theorem realize_groundOpLast (w H t s F : Fin n) (a : Empty → M) (v : Fin n → M) :
    (groundOpLastF w H t s F).Realize a v ↔
      groundOpLast (v w) (v H) (v t) (v s) (v F) := by
  simp only [groundOpLastF,groundOpLast,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_isSuccessor,realize_functionOn,realize_groundRestriction,
    realize_graphAt,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundOpLast.unique {s' F' : M} (h : groundOpLast w H t s F)
    (h' : groundOpLast w H t s' F') (hw : omegaSet w) (hH : functionOn H I) :
    s = s' ∧ F = F' := by
  obtain ⟨i,j,a,hi,hij,ht,hs,hta,ha⟩ := h
  obtain ⟨i',j',a',hi',hij',ht',hs',hta',ha'⟩ := h'
  obtain ⟨B,hb⟩ := ht'
  obtain rfl := (Classical.choose_spec ht).domain_unique hb
  obtain rfl := hij.injective (hw.member_ordinal hi) (hw.member_ordinal hi') hij'
  obtain rfl := ht.single hta hta'
  exact ⟨hs.unique ht hs',hH.single ha ha'⟩

theorem groundOpLast.tuple (h : groundOpLast w H t s F)
    (ht : groundFiniteSequence t A w) : groundFiniteSequence s A w := by
  obtain ⟨i,_,_,hi,_,_,hs,_⟩ := h
  obtain ⟨j,_,ht⟩ := ht
  have h' : functionOn t j := ⟨A,ht⟩
  exact ⟨i,hi,hs.1.bounded_by fun _ _ e => ht.value (h'.domain (e.mono hs.2)) (e.mono hs.2)⟩

theorem groundClosedSets.simultaneous (hw : omegaSet w) (hH : functionOn H I)
    (hf : ∀ i F, graphAt H i F → groundOpSmall w A F) :
    groundClosedSets w A (fun U => ∀ i, belongs i U → ∀ F, graphAt H i F →
      groundOpClosed w F U) := by
  let r := fun t y => ∃ s F, groundOpLast w H t s F ∧ graphAt F s y
  obtain ⟨G,hg,he⟩ := groundOpSmall.of_formula hw A
    (exQ (exQ (groundOpLastF 0 1 2 4 5 ⊓ graphAtF 5 4 3))) ![w,H] r (by
      intro t y
      simp only [r,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_groundOpLast,realize_graphAt]
      rfl) (by
      intro t ht
      by_cases he : ∃ s F, groundOpLast w H t s F
      · obtain ⟨s,F,h⟩ := he
        have hF : groundOpSmall w A F := by
          obtain ⟨_,_,i,_,_,_,_,_,hi⟩ := h
          exact hf i F hi
        obtain ⟨B,hb,hrow⟩ := hF s (h.tuple ht)
        refine ⟨B,hb,?_⟩
        rintro y ⟨s',F',h',hy⟩
        obtain ⟨rfl,rfl⟩ := h.unique h' hw hH
        exact hrow y hy
      · obtain ⟨z,hz,_⟩ := hw.1.1
        refine ⟨z,embeds.subset (hw.transitive _ hz),?_⟩
        rintro y ⟨s,F,h,_⟩
        exact (he ⟨s,F,h⟩).elim)
  refine ⟨G,hg,fun U hu _ hc i hi F hfi s hs y hy => ?_⟩
  obtain ⟨j,hj,hs⟩ := hs
  obtain ⟨k,t,hk,hjk,ht,hst,hti⟩ := groundFiniteSequence.append hw hj hs hi
  have ht' : groundFiniteSequence t U w := ⟨k,hk,ht⟩
  exact hc t ht' y ((he t (ht'.widen hu) y).mpr
    ⟨s,F,⟨j,k,i,hj,hjk,⟨U,ht⟩,⟨⟨U,hs⟩,hst⟩,hti,hfi⟩,hy⟩)

/-- Combine an internal family of requirements, supplied by a formula.
The operation assigned to each index is chosen inside the structure. -/
theorem groundClosedSets.indexed (hw : omegaSet w) (I A : M)
    (φ : Code (n+2)) (v : Fin n → M) (r : M → M → Prop)
    (hr : ∀ i U, φ.Realize default (Fin.snoc (Fin.snoc v i) U) ↔ r i U)
    (h : ∀ i, belongs i I → groundClosedSets w A (r i)) :
    groundClosedSets w A (fun U => ∀ i, belongs i I → belongs i U → r i U) := by
  let b := fun k : Fin n => k.castSucc.castSucc.castSucc.castSucc.castSucc
  let w' := (Fin.last n).castSucc.castSucc.castSucc
  let a := (Fin.last (n+1)).castSucc.castSucc
  let i := (Fin.last (n+2)).castSucc.castSucc
  let f := Fin.last (n+3)
  let u := Fin.last (n+4)
  let ψ := groundOpSmallF w' a f ⊓
    allQ (impQ (isSubsetF u a.castSucc) (impQ (embedsF u w'.castSucc)
      (impQ (groundOpClosedF w'.castSucc f.castSucc u)
        (groundReindex φ (Fin.snoc (Fin.snoc b i) u)))))
  let v' : Fin (n+2) → M := Fin.snoc (Fin.snoc v w) A
  have eq (j G : M) : ψ.Realize default (Fin.snoc (Fin.snoc v' j) G) ↔
      groundOpSmall w A G ∧ ∀ U, isSubset U A → embeds U w → groundOpClosed w G U → r j U := by
    have hb (V : M) : Fin.snoc (Fin.snoc (Fin.snoc v' j) G) V ∘ b = v := by
      funext k
      simp only [b,v',Function.comp_apply,Fin.snoc_castSucc]
    simp only [ψ,w',a,i,f,u,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_all,
      BoundedFormula.realize_imp,realize_groundOpSmall,realize_isSubset,realize_embeds,
      realize_groundOpClosed,realize_groundReindex,Fin.comp_snoc,Fin.snoc_last,
      Fin.snoc_castSucc,hb,hr]
    simp only [v',Fin.snoc_last,Fin.snoc_castSucc]
  obtain ⟨H,hH,he⟩ := ground_uniformize I ψ v' (by
    intro j hj
    simp only [eq]
    exact h j hj)
  simp only [eq] at he
  apply (groundClosedSets.simultaneous hw hH (fun j G e => (he j G e).1)).imp
  intro U hs hc ho j hj hju
  obtain ⟨G,hG,_⟩ := hH.entry hj
  exact (he _ _ hG).2 U hs hc (ho _ hju _ hG)

end Michael.Internal
