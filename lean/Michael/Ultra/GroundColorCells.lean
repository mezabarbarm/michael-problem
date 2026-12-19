module

public import Michael.Ultra.GroundCellDecisions

/-!
# A common color vector for the invariant

A temporary ultrafilter extending the decided rules chooses a digit in
each finite coordinate range. Its choices must be the positive decisions.
Every demand can then be solved with any prescribed initial agreement
with the resulting vector.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {Ω w A C c h v b q N G R l m : M}

def groundColorCells (w c v C : M) : Prop :=
  ∀ i a, graphAt v i a → ∃ r, belongs r C ∧
    ∀ e q N, groundUltraAccept w r q N e → groundSequenceDigit c e i a

variable [M ⊨ ZFC.theory]

theorem groundUltraInvariant.add_cells (ha : groundUltraInvariant Ω w A)
    (hw : omegaSet w) (hΩ : groundUltraEntries w Ω) (hcnt : embeds A w)
    (hh : functionGraph h w w) (hc : functionOn c Ω)
    (hvec : ∀ e x, graphAt c e x → groundColorVector w h x) :
    ∃ C v, isSubset A C ∧ embeds C w ∧ groundUltraInvariant Ω w C ∧
      groundColorVector w h v ∧ groundColorCells w c v C := by
  obtain ⟨o,ho,ho'⟩ := hw.1.1
  obtain ⟨C,hac,hcw,hi,hdec⟩ := ha.decisions hw hΩ hcnt ho' c
  obtain ⟨L,hL,_⟩ := hΩ.lengths
  obtain ⟨U,⟨hu,_⟩,_,_,hheld⟩ := hi.ultrafilter hw hΩ hL
  obtain ⟨v,hv,hv'⟩ := ground_uniformize w (belongsF 4 0 ⊓ groundClusterDigitF 1 2 3 4)
    ![w,c,U] (by
      intro i hi
      obtain ⟨a,ha,hia,_⟩ := hh.2 i hi
      obtain ⟨b,hb,hb'⟩ := hu.cluster_digit hw hc (fun e x h => (hvec e x h).1)
        hi (groundFinite.omega_member ha)
        (fun e b ⟨x,hx,hb⟩ => (hvec e x hx).2 i b a hb hia)
      refine ⟨b,?_⟩
      simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundClusterDigit]
      exact ⟨hb,hb'⟩)
  have d (i a : M) (h : graphAt v i a) : belongs a w ∧ groundClusterDigit c U i a := by
    have h' := hv' i a h
    simp only [BoundedFormula.realize_inf,realize_belongs,realize_groundClusterDigit] at h'
    exact h'
  refine ⟨C,v,hac,hcw,hi,⟨hv.bounded_by (fun i a h => (d i a h).1),?_⟩,?_⟩
  · intro i a b ha hb
    obtain ⟨D,hD,hD'⟩ := (d i a ha).2
    obtain ⟨e,he⟩ := hu.nonempty hD
    obtain ⟨x,hx,hxa⟩ := hD' e he
    exact (hvec e x hx).2 i a b hxa hb
  · intro i a hia
    obtain ⟨ha,D,hD,hD'⟩ := d i a hia
    obtain ⟨r,S,hr,hp,hs⟩ := hdec i a (hv.domain hia) ha
    refine ⟨r,hr,fun e q N hacc => ?_⟩
    rcases hs with hs|hs
    · exact hs e ((groundUltraAccept.cell hw ho' hp).mp hacc)
    obtain ⟨f,hf,_⟩ := hi.uniform hw hΩ hcw
    obtain ⟨F,hF,hF'⟩ := hheld r hr f hf o ho
    obtain ⟨X,hX,hX'⟩ := hu.intersection D F hD hF
    obtain ⟨x,hx⟩ := hu.nonempty hX
    obtain ⟨hxd,hxf⟩ := (hX' x).mp hx
    exact (hs x ((groundUltraAccept.cell hw ho' hp).mp (hF' x hxf)) (hD' x hxd)).elim

theorem groundUltraUniform.solve_prefix (hu : groundUltraUniform Ω w C b)
    (hw : omegaSet w) (hc : functionOn c Ω)
    (hvec : ∀ e x, graphAt c e x → functionGraph x w w)
    (hv : functionGraph v w w) (hcell : groundColorCells w c v C)
    (hd : groundUltraDemand w C R N l q G) (hm : belongs m w) :
    ∃ e, groundUltraSolved Ω w b R N l q G e ∧
      ∀ x, graphAt c e x → samePrefix v x m := by
  let φ : Code 9 := belongsF 8 0 ⊓ exQ (graphAtF 1 7 9 ⊓
    allQ (impQ (groundUltraAcceptF 2 8 3 4 10) (groundSequenceDigitF 5 10 7 9)))
  obtain ⟨F,hF,hF'⟩ := ground_uniformize m φ ![C,v,w,q,N,c,m] (by
    intro i hi
    obtain ⟨a,_,hia,_⟩ := hv.2 i (hw.transitive m hm i hi)
    obtain ⟨r,hr,hr'⟩ := hcell i a hia
    refine ⟨r,?_⟩
    simp only [φ,exQ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs,realize_graphAt,
      realize_groundUltraAccept,realize_groundSequenceDigit]
    exact ⟨hr,a,hia,fun e => hr' e q N⟩)
  have rule (i r : M) (hr : graphAt F i r) :
      belongs r C ∧ ∃ a, graphAt v i a ∧
        ∀ e, groundUltraAccept w r q N e → groundSequenceDigit c e i a := by
    have h := hF' i r hr
    simp only [φ,exQ,allQ,impQ,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
      BoundedFormula.realize_all,BoundedFormula.realize_imp,realize_belongs,realize_graphAt,
      realize_groundUltraAccept,realize_groundSequenceDigit] at h
    exact h
  obtain ⟨T,hT,_⟩ := hF.range
  have ht : groundFinite T w := (groundFinite.omega_member hm).image (hF.onto hT)
  obtain ⟨P,hP⟩ := ground_union₂ R T
  have hpc : isSubset P C := by
    intro r hr
    rcases (hP r).mp hr with h|h
    · exact hd.2.1 r h
    · obtain ⟨i,hi⟩ := (hT r).mp h
      exact (rule i r hi).1
  obtain ⟨e,he,k,D,hp,hn,hl,hr,hg,hx⟩ := hu P N l q G
    ⟨hd.1.union hw ht (fun r => (hP r).mp),hpc,hd.2.2⟩
  refine ⟨e,⟨he,k,D,hp,hn,hl,fun r h => hr r ((hP r).mpr (.inl h)),hg,hx⟩,?_⟩
  intro x hcx i hi a
  have hiw := hw.transitive m hm i hi
  obtain ⟨r,hir,_⟩ := hF.entry hi
  obtain ⟨_,z,hiz,hz⟩ := rule i r hir
  obtain ⟨y,hcy,hy⟩ := hz e (hr r ((hP r).mpr (.inr ((hT r).mpr ⟨i,hir⟩))))
  obtain rfl := hc.single hcx hcy
  exact ⟨fun h => hv.single hiw hiz h ▸ hy,
    fun h => (hvec e x hcx).single hiw hy h ▸ hiz⟩

end Michael.Internal
