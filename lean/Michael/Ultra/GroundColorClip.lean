module

public import Michael.Ultra.GroundColorBatch

/-!
# Restricting the budget at small coordinates

Replacing g(i) by one when g(i) ≤ k preserves growth. A thin family
for that width which includes an approximating vector therefore has
the prescribed colors at all those coordinates.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {w h v c D g k V : M}

omit [M ⊨ ZFC.theory] in
theorem groundWidth.small_prefix (hg : groundWidth w g) (hw : omegaSet w)
    (hk : belongs k w) :
    ∃ m, belongs m w ∧ ∀ i a, graphAt g i a → ¬ belongs k a → belongs i m := by
  obtain ⟨j,hj,hs⟩ := hw.1.2 k hk
  obtain ⟨m,hm,ht⟩ := hg.2.2 j hj
  exact ⟨m,hm,fun i a hia hn => by
    by_contra h'
    exact hn (ht i a hia h' k ((hs k).mpr (.inr rfl)))⟩

theorem groundWidth.clip (hg : groundWidth w g) (hw : omegaSet w)
    (hk : belongs k w) :
    ∃ u, groundWidth w u ∧ ∀ i a, graphAt g i a →
      ∃ t, graphAt u i t ∧ isSubset t a ∧
        (¬ belongs k a → ∀ x y, belongs x t → belongs y t → x = y) := by
  obtain ⟨o,ho,ho'⟩ := hw.1.1
  obtain ⟨j,hj,hs⟩ := hw.1.2 o ho
  have one (x : M) (hx : belongs x j) : x = o := ((hs x).mp hx).resolve_left (ho' x)
  have pos : ¬isEmptySet j := fun he => he o ((hs o).mpr (.inr rfl))
  let φ : Code 5 := exQ (graphAtF 0 3 5 ⊓
    ((belongsF 1 5 ⊓ sameF 4 5) ⊔ (notQ (belongsF 1 5) ⊓ sameF 4 2)))
  obtain ⟨u,hu,hu'⟩ := ground_uniformize w φ ![g,k,j] (by
    intro i hi
    obtain ⟨a,_,hia,_⟩ := hg.1.2 i hi
    simp only [φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_sup,BoundedFormula.realize_not,realize_same,realize_belongs,
      realize_graphAt]
    by_cases h : belongs k a
    · exact ⟨a,a,hia,.inl ⟨h,rfl⟩⟩
    · exact ⟨j,a,hia,.inr ⟨h,rfl⟩⟩)
  have split (i t : M) (hit : graphAt u i t) :
      ∃ a, graphAt g i a ∧ (belongs k a ∧ t = a ∨ ¬ belongs k a ∧ t = j) := by
    have h := hu' i t hit
    simp only [φ,exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      BoundedFormula.realize_sup,BoundedFormula.realize_not,realize_same,realize_belongs,
      realize_graphAt] at h
    exact h
  refine ⟨u,⟨hu.bounded_by ?_,?_,?_⟩,?_⟩
  · intro i t hit
    obtain ⟨a,hia,(_|_)⟩ := split i t hit
    · rename_i h
      exact h.2.symm ▸ hg.1.value (hu.domain hit) hia
    · rename_i h
      exact h.2.symm ▸ hj
  · intro i t hit
    obtain ⟨a,hia,⟨_,rfl⟩|⟨_,rfl⟩⟩ := split i t hit
    · exact hg.2.1 i t hia
    · exact pos
  · intro x hx
    obtain ⟨m,hm,hm'⟩ := hg.small_prefix hw hk
    obtain ⟨n,hn,hn'⟩ := hg.2.2 x hx
    obtain ⟨N,hN,hma,hna⟩ := hw.bound_step hm hn
    refine ⟨N,hN,fun i t hit hin => ?_⟩
    obtain ⟨a,hia,⟨_,rfl⟩|⟨hnk,_⟩⟩ := split i t hit
    · exact hn' i t hia (fun h => hin ((hw.member_ordinal hN).1 n hna i h))
    · exact (hin (hma i (hm' i a hia hnk))).elim
  · intro i a hia
    have hi := (show functionOn g w from ⟨w,hg.1⟩).domain hia
    obtain ⟨t,hit,_⟩ := hu.entry hi
    obtain ⟨a',hia',ht⟩ := split i t hit
    obtain rfl := hg.1.single hi hia hia'
    refine ⟨t,hit,?_⟩
    rcases ht with ⟨h,rfl⟩|⟨_,rfl⟩
    · exact ⟨fun _ => id,fun h' => (h' h).elim⟩
    · refine ⟨?_,fun _ x y hx hy => (one x hx).trans (one y hy).symm⟩
      intro x hx
      rw [one x hx]
      rcases ground_ordinal_compare (hw.member_ordinal ho)
          (hw.member_ordinal (hg.1.value hi hia)) with h|rfl|h
      · exact h
      · exact (hg.2.1 _ _ hia ho').elim
      · exact (ho' _ h).elim

theorem groundWidth.prepare_batch (hg : groundWidth w g) (hw : omegaSet w)
    (hk : belongs k w) (hne : ¬isEmptySet k) :
    ∃ m u, belongs m w ∧ groundWidth w u ∧ ∀ x v c D,
      functionGraph x w w → samePrefix v x m → groundColorNarrow c D u x →
      groundColorBatch c D g v k := by
  obtain ⟨m,hm,hcut⟩ := hg.small_prefix hw hk
  obtain ⟨u,hu,hclip⟩ := hg.clip hw hk
  refine ⟨m,u,hm,hu,?_⟩
  intro x v c D hx hprefix hn i a b hia hib
  have hi := (show functionOn g w from ⟨w,hg.1⟩).domain hia
  obtain ⟨d,_,hid,_⟩ := hx.2 i hi
  obtain ⟨t,hit,hta,hone⟩ := hclip i a hia
  obtain ⟨X,he,hd,hX⟩ := hn i t d hit hid
  refine ⟨X,he.weaken hta,fun h => (hne h).elim,fun z hz => ⟨hX z hz,?_⟩⟩
  intro hka
  obtain rfl := hx.single hi hid ((hprefix i (hcut i a hia hka) b).mp hib)
  obtain ⟨F,hF,hFi⟩ := he
  obtain ⟨r,hr,hzr,_⟩ := hF.2 z (hX z hz)
  obtain ⟨s,hs,hds,_⟩ := hF.2 d hd
  obtain rfl := hone hka r s hr hs
  exact hFi z d r ⟨hzr,hds⟩

end Michael.Internal
