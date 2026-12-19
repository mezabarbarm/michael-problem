module

public import Michael.Ultra.GroundUltraGenericTables

/-! # Positive strictly increasing lengths give consecutive nonempty blocks -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w Ω L U P R t T s i e : M} {G : Set M}

variable {z E H C F l m : M}
namespace groundUltraChain
variable (h : groundUltraChain w z E H)
include h

omit [M ⊨ ZFC.theory] in
theorem entry (hi : belongs i w) :
    ∃ e A m, graphAt z i e ∧ graphAt E i A ∧ graphAt H i m ∧
      pairCode e m A ∧ groundUltraRow w m A := by
  obtain ⟨e,he,_⟩ := h.entries.entry hi
  obtain ⟨A,hA,_⟩ := h.rows.entry hi
  obtain ⟨m,_,hm,_⟩ := h.lengths.2 i hi
  exact ⟨e,A,m,he,hA,hm,h.pairing i e A m he hA hm⟩

theorem growing (hw : omegaSet w) (him : graphAt H i m) : belongs i m := by
  have hon : functionOn H w := ⟨_,h.lengths⟩
  have hi := hon.domain him
  let φ : Code 2 := allQ (impQ (graphAtF 0 1 2) (belongsF 1 2))
  have h' := ground_omega_induction hw φ ![H]
  simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    realize_graphAt,realize_belongs] at h'
  apply h' _ _ i hi m him
  · intro x hx y hxy
    have hxy' : graphAt H x y := hxy
    have hxw := hon.domain hxy'
    obtain ⟨_,_,b,_,_,hxb,_,hy⟩ := h.entry hxw
    obtain rfl := hon.single hxy' hxb
    rcases ((hw.member_ordinal hxw).subset_iff_le (hw.member_ordinal hy.1)).mp
      (fun a ha => (hx a ha).elim) with e|rfl
    · exact e
    · exact (hy.2.1 hx).elim
  · intro x hx ih y hxy a hya
    have hya' : graphAt H y a := hya
    obtain ⟨b,hb,hxb,_⟩ := h.lengths.2 x hx
    have hba := h.increasing x y b a ((hxy x).mpr (.inr rfl)) hxb hya'
    have hyb : isSubset y b := by
      intro d hd
      rcases (hxy d).mp hd with e|rfl
      · exact (hw.member_ordinal hb).1 x (ih b hxb) d e
      · exact ih b hxb
    rcases ((hw.member_ordinal (hon.domain hya')).subset_iff_le
      (hw.member_ordinal hb)).mp hyb with e|rfl
    · exact (hw.member_ordinal (h.lengths.value (hon.domain hya') hya')).1 b hba y e
    · exact hba

theorem prev_iff (hl : groundNodeLeft i z l) :
    (isEmptySet i ∧ isEmptySet l) ∨ ∃ j, isSuccessor j i ∧ graphAt H j l := by
  rcases hl with h0|⟨j,e,A,hji,hje,hp⟩
  · exact .inl h0
  obtain ⟨d,B,m,hjd,_,hjm,hp',_⟩ := h.entry (h.entries.domain hje)
  obtain rfl := h.entries.single hje hjd
  obtain ⟨rfl,rfl⟩ := hp.inj hp'
  exact .inr ⟨j,hji,hjm⟩

theorem layout (hw : omegaSet w) (hF : functionGraph F w w) (hC : functionGraph C w w)
    (hcut : ∀ i l, graphAt F i l → groundNodeLeft i z l)
    (hb : ∀ j i r A t k b, belongs j i → graphAt C i r → graphAt E j A →
      belongs t A → graphAt t k b → isSubset b r) :
    ∃ B, groundSlowLayout w B E F H C := by
  have hfon : functionOn F w := ⟨_,hF⟩
  have hhon : functionOn H w := ⟨_,h.lengths⟩
  obtain ⟨B,hB,_⟩ := ground_sequences w hw
  refine ⟨B,⟨⟨⟨h.rows,?_⟩,?_⟩,hfon,hhon,⟨_,hC⟩,?_,?_,?_,hb⟩⟩
  · intro i A hiA
    obtain ⟨_,A',m,_,hiA',_,_,hrow⟩ := h.entry (h.rows.domain hiA)
    obtain rfl := h.rows.single hiA hiA'
    refine ⟨fun t ht => (hB t).mpr ⟨m,hrow.1,(hrow.2.2.2.2 t ht).1⟩,hrow.2.2.1,?_⟩
    by_contra hn
    exact hrow.2.2.2.1 (fun t ht => hn ⟨t,ht⟩)
  · intro i hi
    obtain ⟨_,A,m,_,hiA,him,_,hrow⟩ := h.entry hi
    obtain ⟨l,hl,hil,_⟩ := hF.2 i hi
    obtain ⟨r,_,hir,_⟩ := hC.2 i hi
    refine ⟨l,m,r,A,hil,him,hir,hiA,hl,?_,hrow⟩
    intro x hx
    rcases h.prev_iff (hcut i l hil) with ⟨h0,_⟩|⟨j,hji,hjl⟩
    · exact (h0 x hx).elim
    rcases (hji x).mp hx with e|rfl
    · exact (hw.member_ordinal hl).1 j (h.growing hw hjl) x e
    · exact h.growing hw hjl
  · intro i l m hil him
    rcases h.prev_iff (hcut i l hil) with ⟨h0,hl⟩|⟨j,hji,hjl⟩
    · exact h0.unique hl ▸ h.growing hw him
    · exact h.increasing j i l m ((hji j).mpr (.inr rfl)) hjl him
  · intro i l hil
    rcases h.prev_iff (hcut i l hil) with ⟨_,hl⟩|⟨j,hji,hjl⟩
    · exact .inl hl
    · exact .inr ⟨j,(hji j).mpr (.inr rfl),hjl⟩
  · intro j i m l hji hjm hil
    rcases h.prev_iff (hcut i l hil) with ⟨h0,_⟩|⟨k,hki,hkl⟩
    · exact (h0 j hji).elim
    rcases (hki j).mp hji with e|rfl
    · exact (hw.member_ordinal (hF.value (hfon.domain hil) hil)).1 m (h.increasing j k m l e hjm hkl)
    · obtain rfl := hhon.single hjm hkl
      exact fun _ e => e

end groundUltraChain
end Michael.Internal
