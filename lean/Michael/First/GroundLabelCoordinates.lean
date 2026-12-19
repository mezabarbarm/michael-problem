module

public import Michael.First.GroundLabelArray

/-!
# Coordinates for internal closed projections

A chart for a pair of Baire reals is a continuous surjection from
Baire space. A countable discrete set can be read from the first
digit. Both operations use graphs in the given model.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

structure groundBairePair (w X p : M) : Prop where
  read : ∀ z, belongs z X → ∃ x y, belongs x X ∧ belongs y X ∧ atomLookup p z x y
  write : ∀ x y, belongs x X → belongs y X → ∃ z, belongs z X ∧ atomLookup p z x y
  modulus : ∀ m, belongs m w → ∃ k, belongs k w ∧ ∀ z z' x y x' y',
    samePrefix z z' k → atomLookup p z x y → atomLookup p z' x' y' →
    samePrefix x x' m ∧ samePrefix y y' m

structure groundBaireDigit (w X D p : M) : Prop where
  graph : surjectiveGraph p X D
  modulus : ∃ k, belongs k w ∧ ∀ z z' x x',
    samePrefix z z' k → graphAt p z x → graphAt p z' x' → x = x'

variable [M ⊨ ZFC.theory] {w I c e o i k l z y x F m n' X D : M}

theorem ground_definable_relation (A B : M) (φ : Code (n+2)) (v : Fin n → M)
    (r : M → M → Prop)
    (hr : ∀ a b, φ.Realize default (Fin.snoc (Fin.snoc v a) b) ↔ r a b) :
    ∃ R, ∀ a b, graphAt R a b ↔ belongs a A ∧ belongs b B ∧ r a b := by
  obtain ⟨R,hR⟩ := ground_graph A B φ v
  refine ⟨R,fun a b => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,hp'⟩
    obtain ⟨_,ha,_,hb,h,hp''⟩ := (hR _).mp hp
    obtain ⟨rfl,rfl⟩ := hp'.inj hp''
    exact ⟨ha,hb,(hr a b).mp h⟩
  · rintro ⟨ha,hb,h⟩
    obtain ⟨p,hp⟩ := pairCode_exists a b
    exact ⟨p,(hR _).mpr ⟨a,ha,b,hb,(hr a b).mpr h,hp⟩,hp⟩

theorem ground_definable_ternary (A B C : M) (φ : Code (n+2)) (v : Fin n → M)
    (r : M → M → M → Prop)
    (hr : ∀ a p, φ.Realize default (Fin.snoc (Fin.snoc v a) p) ↔
      ∃ b c, pairCode p b c ∧ r a b c) :
    ∃ R, ∀ a b c, atomLookup R a b c ↔ belongs a A ∧ belongs b B ∧ belongs c C ∧ r a b c := by
  obtain ⟨U,hU,_⟩ := ground_product B C
  obtain ⟨R,hR⟩ := ground_definable_relation A U φ v _ hr
  refine ⟨R,fun a b c => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨ha,hp',_,_,hp'',h⟩ := (hR _ _).mp h
    obtain ⟨_,hb,_,hc,hp'''⟩ := (hU _).mp hp'
    obtain ⟨rfl,rfl⟩ := hp.inj hp''
    obtain ⟨rfl,rfl⟩ := hp.inj hp'''
    exact ⟨ha,hb,hc,h⟩
  · rintro ⟨ha,hb,hc,h⟩
    obtain ⟨p,hp⟩ := pairCode_exists b c
    exact ⟨p,hp,(hR _ _).mpr ⟨ha,(hU _).mpr ⟨b,hb,c,hc,hp⟩,b,c,hp,h⟩⟩

theorem ground_baire_pair (hw : omegaSet w) (hX : groundFunctions X w w) :
    ∃ p, groundBairePair w X p := by
  obtain ⟨c,hc⟩ := ground_array hw (embeds.refl w)
  obtain ⟨e,he,he'⟩ := hw.1.1
  obtain ⟨o,ho,heo⟩ := hw.1.2 _ he
  let φ : Code 6 := exQ (exQ (pairCodeF 5 6 7 ⊓ groundDualF 0 1 2 3 4 6 7))
  obtain ⟨p,hp⟩ := ground_definable_ternary X X X φ ![w,c,e,o] (groundDual w c e o)
    (by
      intro z u
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_pairCode,realize_groundDual]
      rfl)
  refine ⟨p,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,_⟩ := hc.read he ((hX z).mp hz)
    obtain ⟨y,hy,_⟩ := hc.read ho ((hX z).mp hz)
    have hx' := (hX _).mpr hx.1
    have hy' := (hX _).mpr hy.1
    exact ⟨x,y,hx',hy',(hp _ _ _).mpr ⟨hz,hx',hy',hx,hy⟩⟩
  · intro x y hx hy
    obtain ⟨G,hG,hG'⟩ := ground_uniformize w
      ((sameF 3 0 ⊓ sameF 4 1) ⊔ (notQ (sameF 3 0) ⊓ sameF 4 2)) ![e,x,y] (by
        intro i _
        simp only [notQ,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
          BoundedFormula.realize_not,realize_same]
        by_cases hi : i = e
        · exact ⟨x,.inl ⟨hi,rfl⟩⟩
        · exact ⟨y,.inr ⟨hi,rfl⟩⟩)
    simp only [notQ,BoundedFormula.realize_sup,BoundedFormula.realize_inf,
      BoundedFormula.realize_not,realize_same] at hG'
    change ∀ i u, graphAt G i u → (i = e ∧ u = x) ∨ (¬ i = e ∧ u = y) at hG'
    have hg : functionGraph G w X := hG.bounded_by (by
      intro i u hu
      rcases hG' _ _ hu with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact hx
      · exact hy)
    obtain ⟨z,hz,hz'⟩ := hc.write hw hX hg
    refine ⟨z,hz,(hp _ _ _).mpr ⟨hz,hx,hy,?_,?_⟩⟩
    · obtain ⟨a,ha,_⟩ := hG.entry he
      rcases hG' _ _ ha with ⟨_,ha'⟩ | ⟨ha',_⟩
      · exact ha' ▸ hz' _ _ ha
      · exact (ha' rfl).elim
    · obtain ⟨a,ha,_⟩ := hG.entry ho
      rcases hG' _ _ ha with ⟨ha',_⟩ | ⟨_,ha'⟩
      · exact (he' _ (ha' ▸ (heo e).mpr (.inr rfl))).elim
      · exact ha' ▸ hz' _ _ ha
  · intro m hm
    obtain ⟨a,ha,ha'⟩ := hc.modulus hw he hm
    obtain ⟨b,hb,hb'⟩ := hc.modulus hw ho hm
    obtain ⟨k,hk,hak,hbk⟩ := hw.bound_step ha hb
    refine ⟨k,hk,?_⟩
    intro z z' x y x' y' hz h h'
    obtain ⟨_,_,_,hx,hy⟩ := (hp _ _ _).mp h
    obtain ⟨_,_,_,hx',hy'⟩ := (hp _ _ _).mp h'
    exact ⟨ha' _ _ _ _ (fun i hi => hz _ (hak i hi)) hx hx',
      hb' _ _ _ _ (fun i hi => hz _ ((hw.member_ordinal hk).1 _ hbk _ hi)) hy hy'⟩

theorem ground_baire_digit (hw : omegaSet w) (hX : groundFunctions X w w)
    (hD : embeds D w) (hx : belongs x D) : ∃ p, groundBaireDigit w X D p := by
  obtain ⟨e,he,_⟩ := hw.1.1
  obtain ⟨o,ho,heo⟩ := hw.1.2 e he
  obtain ⟨u,hu⟩ := hD.surjection hx
  obtain ⟨p,hp,hp'⟩ := ground_uniformize X
    (exQ (graphAtF 2 0 4 ⊓ graphAtF 1 4 3)) ![e,u] (by
      intro z hz
      obtain ⟨i,hi,hi',_⟩ := ((hX z).mp hz).2 _ he
      obtain ⟨a,_,ha,_⟩ := hu.1.2 i hi
      simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
      exact ⟨a,i,hi',ha⟩)
  simp only [exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at hp'
  have hfd : functionOn u w := ⟨D,hu.1⟩
  refine ⟨p,⟨hp.bounded_by ?_,?_⟩,o,ho,?_⟩
  · intro z a ha
    obtain ⟨_,_,hu'⟩ := hp' _ _ ha
    exact hu.1.value (hfd.domain hu') hu'
  · intro a ha
    obtain ⟨i,hi,hi'⟩ := hu.2 a ha
    obtain ⟨z,hz,hz'⟩ := ground_definable_function w w (sameF 2 0) ![i] (fun _ a => a = i)
      (fun _ _ => realize_same _ _ _ _) (fun _ _ => ⟨i,rfl,fun _ h => h⟩)
      (fun _ _ _ h => h.symm ▸ hi)
    have hzX := (hX z).mpr hz
    obtain ⟨a',ha',_⟩ := hp.entry hzX
    obtain ⟨j,hj,hj'⟩ := hp' _ _ ha'
    obtain rfl := (hz' _ he _).mp hj
    exact ⟨z,hzX,hfd.single hj' hi' ▸ ha'⟩
  · intro z z' a a' heq ha ha'
    obtain ⟨i,hi,hi'⟩ := hp' _ _ ha
    obtain ⟨j,hj,hj'⟩ := hp' _ _ ha'
    have hz := (hX z').mp (hp.domain ha')
    obtain rfl := hz.single he ((heq _ ((heo e).mpr (.inr rfl)) i).mp hi) hj
    exact hfd.single hi' hj'

end Michael.Internal
