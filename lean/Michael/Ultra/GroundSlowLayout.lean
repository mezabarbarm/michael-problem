module

public import Michael.Ultra.GroundSlowTrace

/-!
# Constructing the concatenation and its pointwise running maximum

This builds the output in the given model, with no standardness assumption.
The layout records the ordered partition and bounds supplied by the rows.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M]
variable {w B E L U C F v y i j k m l r t : M}

/-- The cuts and the estimate for previous rows are independent of the word. -/
structure groundSlowLayout (w B E L U C : M)  : Prop extends groundSlowFrame w B E L U C where
  left : functionOn L w
  right : functionOn U w
  prev : functionOn C w
  spans : ∀ i l m, graphAt L i l → graphAt U i m → belongs l m
  start : ∀ i l, graphAt L i l → isEmptySet l ∨ ∃ j, belongs j i ∧ graphAt U j l
  ordered : ∀ j i m l, belongs j i → graphAt U j m → graphAt L i l → isSubset m l
  bound : ∀ j i r A t k b, belongs j i → graphAt C i r → graphAt E j A →
    belongs t A → graphAt t k b → isSubset b r

def groundSlowDigit (L U F k b : M) : Prop :=
  ∃ i l m t, graphAt L i l ∧ graphAt U i m ∧ graphAt F i t ∧
    isSubset l k ∧ belongs k m ∧ graphAt t k b

variable [M ⊨ ZFC.theory]

theorem groundSlowPeak.exists_output (hw : omegaSet w) (hv : functionGraph v w w) :
    ∃ y, functionGraph y w w ∧ groundSlowPeak v y := by
  let φ : Code 3 := allQ (allQ (impQ (isSubsetF 3 1) (impQ (graphAtF 0 3 4) (belongsF 4 2))))
  have he (k b : M) : φ.Realize default (Fin.snoc (Fin.snoc ![v] k) b) ↔
      ∀ j c, isSubset j k → graphAt v j c → belongs c b := by
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      realize_isSubset,realize_graphAt,realize_belongs]
    rfl
  let ψ : Code 3 := allQ (allQ (impQ (isSubsetF 3 1) (impQ (graphAtF 0 3 4) (isSubsetF 4 2))))
    ⊓ exQ (isSubsetF 3 1 ⊓ graphAtF 0 3 2)
  have he' (k b : M) : ψ.Realize default (Fin.snoc (Fin.snoc ![v] k) b) ↔
      (∀ j c, isSubset j k → graphAt v j c → isSubset c b) ∧
      ∃ j, isSubset j k ∧ graphAt v j b := by
    simp only [ψ,allQ,exQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_isSubset,realize_graphAt]
    rfl
  have hv' : functionOn v w := ⟨w,hv⟩
  obtain ⟨y,hy,h⟩ := ground_uniformize w ψ ![v] (by
    intro k hk
    obtain ⟨s,hs,hks⟩ := hw.1.2 k hk
    obtain ⟨b,hb,hh⟩ := (groundFinite.omega_member hs).values_bounded_on hw hv
      (hw.transitive s hs)
    obtain ⟨D,hD⟩ := ground_separate w φ (Fin.snoc ![v] k)
    simp only [he] at hD
    have hbd : belongs b D := by
      apply (hD b).mpr
      refine ⟨hb,?_⟩
      intro j c hjk hjc
      exact hh j c ((hks j).mpr
        (((hw.member_ordinal (hv'.domain hjc)).subset_iff_le (hw.member_ordinal hk)).mp hjk)) hjc
    obtain ⟨a,ha,hmin⟩ := ground_minimal ⟨b,hbd⟩
    obtain ⟨ha,hab⟩ := (hD a).mp ha
    obtain ⟨z,_,hkz,_⟩ := hv.2 k hk
    rcases hw.zero_or_successor ha with h0 | ⟨c,hc,hca⟩
    · exact (h0 z (hab k z (fun _ e => e) hkz)).elim
    refine ⟨c,(he' k c).mpr ⟨?_,?_⟩⟩
    · intro j d hjk hjd
      exact ((hw.member_ordinal (hv.value (hv'.domain hjd) hjd)).subset_iff_le
        (hw.member_ordinal hc)).mpr ((hca d).mp (hab j d hjk hjd))
    · by_contra hnone
      apply hmin c ((hca c).mpr (.inr rfl))
      apply (hD c).mpr
      refine ⟨hc,?_⟩
      intro j d hjk hjd
      rcases (hca d).mp (hab j d hjk hjd) with hdc | rfl
      · exact hdc
      · exact (hnone ⟨j,hjk,hjd⟩).elim)
  simp only [he'] at h
  refine ⟨y,hy.bounded_by ?_,h⟩
  intro k b hkb
  obtain ⟨j,_,hjb⟩ := (h k b hkb).2
  exact hv.value (hv'.domain hjb) hjb

namespace groundSlowLayout
variable (h : groundSlowLayout w B E L U C)
include h

theorem cover (hw : omegaSet w) (hk : belongs k w) :
    ∃ i l m, graphAt L i l ∧ graphAt U i m ∧ isSubset l k ∧ belongs k m := by
  obtain ⟨D,hD⟩ := ground_separate w (exQ (graphAtF 0 2 3 ⊓ belongsF 1 3)) ![U,k]
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_graphAt,realize_belongs] at hD
  change ∀ i, belongs i D ↔ belongs i w ∧ ∃ m, graphAt U i m ∧ belongs k m at hD
  obtain ⟨l,m,_,_,hkl,hkm,_,_,hl,hkl',hrow⟩ := h.row k hk
  have hkD := (hD k).mpr ⟨hk,m,hkm,(hw.member_ordinal hk).subset_mem (hw.member_ordinal hl)
    (hw.member_ordinal hrow.1) hkl' (h.spans k l m hkl hkm)⟩
  obtain ⟨i,hi,hmin⟩ := ground_minimal ⟨k,hkD⟩
  obtain ⟨hi,m,him,hkm⟩ := (hD i).mp hi
  obtain ⟨l,_,_,_,hil,_,_,_,hl,_,_⟩ := h.row i hi
  refine ⟨i,l,m,hil,him,?_,hkm⟩
  rcases ground_ordinal_compare (hw.member_ordinal hl) (hw.member_ordinal hk) with e|rfl|e
  · exact (hw.member_ordinal hk).1 l e
  · exact fun _ hx => hx
  · rcases h.start i l hil with h0|⟨j,hji,hjl⟩
    · exact (h0 k e).elim
    · exact (hmin j hji ((hD j).mpr ⟨h.right.domain hjl,l,hjl,e⟩)).elim

theorem digit_in (hw : omegaSet w) (hF : groundLabelWord w B E F)
    (hil : graphAt L i l) (him : graphAt U i m) (hit : graphAt F i t)
    (hlk : isSubset l k) (hkm : belongs k m) {b : M}
    (hd : groundSlowDigit L U F k b) : graphAt t k b := by
  obtain ⟨j,l',m',t',hjl,hjm,hjt,hlk',hkm',hb⟩ := hd
  rcases ground_ordinal_compare (hw.member_ordinal (h.left.domain hil))
    (hw.member_ordinal (h.left.domain hjl)) with e|rfl|e
  · exact (ground_not_self k (hlk' k (h.ordered i j m l' e him hjl k hkm))).elim
  · obtain rfl := hF.1.single (h.left.domain hil) hit hjt
    exact hb
  · exact (ground_not_self k (hlk k (h.ordered j i m' l e hjm hil k hkm'))).elim

set_option maxHeartbeats 600000 in
theorem output (hw : omegaSet w) (hF : groundLabelWord w B E F) :
    ∃ v y, functionGraph v w w ∧ functionGraph y w w ∧ groundSlowPeak v y ∧
      ∀ i l m r t, graphAt L i l → graphAt U i m → graphAt C i r →
        graphAt F i t → groundSlowBlock l m r t v := by
  let ψ : Code 5 := exQ (exQ (exQ (exQ (graphAtF 0 5 6 ⊓ (graphAtF 1 5 7 ⊓
    (graphAtF 2 5 8 ⊓ (isSubsetF 6 3 ⊓ (belongsF 3 7 ⊓ graphAtF 8 3 4))))))))
  have he (k b : M) : ψ.Realize default (Fin.snoc (Fin.snoc ![L,U,F] k) b) ↔
      groundSlowDigit L U F k b := by
    simp only [ψ,groundSlowDigit,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_isSubset,realize_belongs]
    rfl
  have ht {i t m : M} (him : graphAt U i m) (hit : graphAt F i t) : functionGraph t m w := by
    obtain ⟨_,m',_,A,_,him',_,hiA,_,_,hrow⟩ := h.row i (h.right.domain him)
    obtain rfl := h.right.single him him'
    exact (hrow.2.2.2.2 t (hF.2 i t A hit hiA)).1
  obtain ⟨v,hv,hread⟩ := ground_uniformize w ψ ![L,U,F] (by
    intro k hk
    obtain ⟨i,l,m,hil,him,hlk,hkm⟩ := h.cover hw hk
    obtain ⟨t,_,hit,_⟩ := hF.1.2 i (h.left.domain hil)
    obtain ⟨b,_,hkb,_⟩ := (ht him hit).2 k hkm
    exact ⟨b,(he k b).mpr ⟨i,l,m,t,hil,him,hit,hlk,hkm,hkb⟩⟩)
  simp only [he] at hread
  have hvw : functionGraph v w w := by
    apply hv.bounded_by
    intro k b hkb
    obtain ⟨_,_,_,_,_,him,hit,_,hkm,hb⟩ := hread k b hkb
    exact (ht him hit).value hkm hb
  obtain ⟨y,hy,hp⟩ := groundSlowPeak.exists_output hw hvw
  refine ⟨v,y,hvw,hy,hp,?_⟩
  intro i l m r t hil him hir hit
  refine ⟨?_,fun k b hlk hkm hkb => h.digit_in hw hF hil him hit hlk hkm (hread k b hkb)⟩
  intro k b hkl hkb
  obtain ⟨j,l',m',s,hjl,hjm,hjs,hlk',hkm',hsk⟩ := hread k b hkb
  have hji : belongs j i := by
    rcases ground_ordinal_compare (hw.member_ordinal (h.left.domain hjl))
      (hw.member_ordinal (h.left.domain hil)) with e|rfl|e
    · exact e
    · obtain rfl := h.left.single hil hjl
      exact (ground_not_self k (hlk' k hkl)).elim
    · have hml := h.ordered i j m l' e him hjl
      have hll := hlk' l (hml l (h.spans i l m hil him))
      exact (ground_not_self k ((hw.member_ordinal (hv.domain hkb)).1 l hll k hkl)).elim
  obtain ⟨A,hA,_⟩ := h.alphabet.1.entry (h.left.domain hjl)
  exact h.bound j i r A s k b hji hir hA (hF.2 j s A hjs hA) hsk

end groundSlowLayout
end Michael.Internal
