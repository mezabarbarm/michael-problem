module

public import Michael.Ultra.GroundTreeEdges

/-! # Counting the possible colors of all surviving nodes -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {Ω U w T V F I g s i a m X : M}

def groundTreeRoom (V F I s i a m X : M) : Prop :=
  embeds X m ∧ (∀ d, groundSequenceDigit V s i d → belongs d X) ∧
    ∀ t k H, graphAt I t k → belongs k a → graphAt F t H →
      ∀ d, groundColorOccurs V H i d → belongs d X

def groundTreeRoomF (V F I s i a m X : Fin n) : Code n :=
  let z := fun {m : ℕ} (x : Fin m) => x.castSucc.castSucc.castSucc
  let t := (Fin.last n).castSucc.castSucc
  let k := (Fin.last (n+1)).castSucc
  let H := Fin.last (n+2)
  let d := Fin.last (n+3)
  embedsF X m ⊓
    (allQ (impQ (groundSequenceDigitF V.castSucc s.castSucc i.castSucc (Fin.last n))
      (belongsF (Fin.last n) X.castSucc)) ⊓
      allQ (allQ (allQ (impQ (graphAtF (z I) t k) (impQ (belongsF k (z a))
        (impQ (graphAtF (z F) t H) (allQ (impQ
          (groundColorOccursF (z V).castSucc H.castSucc (z i).castSucc d)
          (belongsF d (z X).castSucc)))))))))

theorem realize_groundTreeRoom (V F I s i a m X : Fin n) (e : Empty → M) (v : Fin n → M) :
    (groundTreeRoomF V F I s i a m X).Realize e v ↔
      groundTreeRoom (v V) (v F) (v I) (v s) (v i) (v a) (v m) (v X) := by
  simp only [groundTreeRoomF,groundTreeRoom,allQ,impQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_inf,realize_graphAt,realize_belongs,
    realize_embeds,realize_groundSequenceDigit,realize_groundColorOccurs,
    Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem embeds.positive (ht : embeds T w) (hw : omegaSet w) :
    ∃ I, injectiveGraph I T w ∧ ∀ t k, graphAt I t k → ¬ isEmptySet k := by
  obtain ⟨J,hJ⟩ := ht
  obtain ⟨I,hI,hI'⟩ := ground_uniformize T (exQ (graphAtF 0 1 3 ⊓ isSuccessorF 3 2)) ![J] (by
    intro t h
    obtain ⟨j,hj,hjt,_⟩ := hJ.1.2 t h
    obtain ⟨k,_,hk⟩ := hw.1.2 j hj
    refine ⟨k,?_⟩
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_isSuccessor]
    exact ⟨j,hjt,hk⟩)
  have h (t k : M) (hk : graphAt I t k) :
      ∃ j, belongs j w ∧ graphAt J t j ∧ isSuccessor j k := by
    have h := hI' t k hk
    simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_isSuccessor] at h
    obtain ⟨j,hj,hjk⟩ := h
    exact ⟨j,hJ.1.value (hI.domain hk) hj,hj,hjk⟩
  refine ⟨I,⟨hI.bounded_by ?_,?_⟩,?_⟩
  · intro t k hk
    obtain ⟨j,hj,_,hjk⟩ := h t k hk
    obtain ⟨k',hk',hs⟩ := hw.1.2 j hj
    exact hs.unique hjk ▸ hk'
  · rintro t u k ⟨ht,hu⟩
    obtain ⟨j,hj,hjt,hjk⟩ := h t k ht
    obtain ⟨p,hp,hpu,hpk⟩ := h u k hu
    obtain rfl := isSuccessor.injective (hw.member_ordinal hj) (hw.member_ordinal hp) hjk hpk
    exact hJ.2 _ _ _ ⟨hjt,hpu⟩
  · intro t k hk he
    obtain ⟨j,_,_,hjk⟩ := h t k hk
    exact he j ((hjk j).mpr (.inr rfl))

theorem ground_tree_room (hw : omegaSet w) (hg : groundWidth w g)
    (hg' : graphAt g i a) (hsq : ∀ Y, groundProduct Y a a → embeds Y m)
    (hv : functionOn V T) (hvec : ∀ t v, graphAt V t v → functionGraph v w w)
    (hs : belongs s T) (hI : injectiveGraph I T w)
    (hpos : ∀ t k, graphAt I t k → ¬ isEmptySet k)
    (hF : functionOn F T)
    (hedge : ∀ t k H, graphAt I t k → graphAt F t H → groundTreeEdges Ω U T V g t k H) :
    ∃ X, groundTreeRoom V F I s i a m X := by
  have hi := (show functionOn g w from ⟨w,hg.1⟩).domain hg'
  have ha := hg.1.value hi hg'
  have hne := hg.2.1 i a hg'
  obtain ⟨v,hv',_⟩ := hv.entry hs
  obtain ⟨b,_,hb,_⟩ := (hvec s v hv').2 i hi
  let φ : Code 8 := embedsF 7 0 ⊓ (impQ (isEmptySetF 6) (belongsF 1 7) ⊓
    allQ (allQ (impQ (graphAtF 2 8 6) (impQ (graphAtF 3 8 9)
      (allQ (impQ (groundColorOccursF 4 9 5 10) (belongsF 10 7)))))))
  obtain ⟨G,hG,hG'⟩ := ground_uniformize a φ ![a,b,I,F,V,i] (by
    intro k _
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_embeds,realize_isEmptySet,realize_belongs,
      realize_graphAt,realize_groundColorOccurs]
    by_cases h : ∃ t, graphAt I t k
    · obtain ⟨t,ht⟩ := h
      obtain ⟨H,hH,_⟩ := hF.entry ((show functionOn I T from ⟨w,hI.1⟩).domain ht)
      obtain ⟨X,hX,hocc⟩ := (hedge t k H ht hH).2.2 i a hg'
      refine ⟨X,hX,fun h => (hpos t k ht h).elim,?_⟩
      intro u Y hu hy d hd
      obtain rfl := hI.2 _ _ _ ⟨ht,hu⟩
      obtain rfl := hF.single hH hy
      exact (hocc d hd).1
    obtain ⟨X,hx⟩ := doubleton_exists b b
    exact ⟨X,(singleton_iff.mpr hx).embed_nonempty hne,fun _ => (hx b).mpr (.inr rfl),
      fun t _ ht => (h ⟨t,ht⟩).elim⟩)
  have bound (k X : M) (hx : graphAt G k X) : embeds X a ∧
      (isEmptySet k → belongs b X) ∧ ∀ t H, graphAt I t k → graphAt F t H →
        ∀ d, groundColorOccurs V H i d → belongs d X := by
    have h := hG' k X hx
    simp only [φ,allQ,impQ,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_inf,realize_embeds,realize_isEmptySet,realize_belongs,
      realize_graphAt,realize_groundColorOccurs] at h
    exact h
  obtain ⟨X,hX⟩ := hG.union_range
  obtain ⟨Y,hY,_⟩ := ground_product a a
  refine ⟨X,(embeds_indexed_union_product hY (embeds.refl a) hG
    (fun k _ D h => (bound k D h).1) ?_).trans (hsq Y hY),?_,?_⟩
  · intro d hd
    obtain ⟨k,D,hk,hD⟩ := (hX d).mp hd
    exact ⟨k,hG.domain hk,D,hk,hD⟩
  · intro d hd
    obtain rfl := hd.unique hv hvec ⟨v,hv',hb⟩
    obtain ⟨o,ho,ho'⟩ := hw.1.1
    have hoa : belongs o a := by
      rcases ground_ordinal_compare (hw.member_ordinal ho) (hw.member_ordinal ha) with h|rfl|h
      · exact h
      · exact (hne ho').elim
      · exact (ho' _ h).elim
    obtain ⟨D,hoD,_⟩ := hG.entry hoa
    exact (hX d).mpr ⟨o,D,hoD,(bound o D hoD).2.1 ho'⟩
  · intro t k H htk hka htH d hd
    obtain ⟨Z,hkz,_⟩ := hG.entry hka
    exact (hX d).mpr ⟨k,Z,hkz,(bound k Z hkz).2.2 t H htk htH d hd⟩

end Michael.Internal
