module

public import Michael.Forcing.GroundProjection
public import Michael.Forcing.GroundCountableUnion

/-!
# Unions of internally countable coherent families of histories

The index set I consists of domains and F(i) is a history on i. The
support graph is built by Replacement. The proof also applies at an
internal ordinal of countable cofinality, with I a cofinal family of
proper initial segments. It does not turn an external countable sequence
of histories into an element of the ground.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {I F D C w p q i j T : M}

theorem groundHistory.small (hp : groundHistory p i C w) {S : M}
    [M ⊨ ZFC.theory] (hS : groundSupport S p i) : embeds S w := by
  obtain ⟨_,S',hS',hs⟩ := hp
  exact (ground_support p i).unique hS' hS ▸ hs

variable [M ⊨ ZFC.theory]

theorem ground_support_graph (hf : functionOn F I) :
    ∃ G, functionOn G I ∧ ∀ i, belongs i I → ∀ S,
      graphAt G i S ↔ ∃ p, graphAt F i p ∧ groundSupport S p i := by
  let φ : Code 3 := exQ (graphAtF 0 1 3 ⊓ groundSupportF 2 3 1)
  have hφ (i S : M) : φ.Realize default (Fin.snoc (Fin.snoc ![F] i) S) ↔
      ∃ p, graphAt F i p ∧ groundSupport S p i := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_graphAt,realize_groundSupport]
    rfl
  obtain ⟨B,G,hG,h⟩ := ground_function I φ ![F] (fun i hi => by
    simp only [hφ]
    obtain ⟨p,hp,hu⟩ := hf.entry hi
    obtain ⟨S,hS,hs⟩ := ground_support p i
    refine ⟨S,⟨p,hp,hS⟩,?_⟩
    rintro U ⟨q,hq,hU⟩
    exact hs U (hu q hq ▸ hU))
  exact ⟨G,⟨B,hG.1⟩,fun i hi S => (h i hi S).trans (hφ i S)⟩

/-- Any history candidate whose nonblank letters are covered by a
countably indexed ground family has internally countable support. -/
theorem groundSmallSupport.of_cover (hw : omegaSet w) (hi : embeds I w)
    (hf : functionOn F I) (hh : ∀ i p, graphAt F i p → groundHistory p i C w)
    (hc : ∀ j, belongs j D → groundActive q j →
      ∃ i p, graphAt F i p ∧ groundActive p j) : groundSmallSupport q D w := by
  obtain ⟨G,hG,h⟩ := ground_support_graph hf
  obtain ⟨S,hS,_⟩ := ground_support q D
  refine ⟨S,hS,embeds_indexed_union_omega hw hi hG ?_ ?_⟩
  · intro i hi U hU
    obtain ⟨p,hp,hu⟩ := (h i hi U).mp hU
    exact (hh i p hp).small hu
  · intro j hj
    obtain ⟨hjd,hj'⟩ := (hS j).mp hj
    obtain ⟨i,p,hp,x,hx,hn⟩ := hc j hjd hj'
    have hi := hf.domain hp
    obtain ⟨U,hu,_⟩ := ground_support p i
    exact ⟨i,hi,U,(h i hi U).mpr ⟨p,hp,hu⟩,
      (hu j).mpr ⟨(hh i p hp).1.1.domain hx,x,hx,hn⟩⟩

/-- Glue graphs that agree on intersections. Domains need not be linearly
ordered. Both the resulting history and its injection into ω are internal. -/
theorem ground_history_union (hw : omegaSet w) (hi : embeds I w) (hd : unionSet D I)
    (hf : functionOn F I) (hh : ∀ i p, graphAt F i p → groundHistory p i C w)
    (hcoh : ∀ i p k r, graphAt F i p → graphAt F k r →
      ∀ j x y, graphAt p j x → graphAt r j y → x = y) :
    ∃! q, groundHistory q D C w ∧ ∀ i p, graphAt F i p → groundRestriction p q i := by
  let φ : Code 3 := exQ (exQ (graphAtF 0 3 4 ⊓ graphAtF 4 1 2))
  have hφ (j x : M) : φ.Realize default (Fin.snoc (Fin.snoc ![F] j) x) ↔
      ∃ i p, graphAt F i p ∧ graphAt p j x := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
    rfl
  obtain ⟨B,q,hq,h⟩ := ground_function D φ ![F] (fun j hj => by
    simp only [hφ]
    obtain ⟨i,hi,hji⟩ := (hd j).mp hj
    obtain ⟨p,hp,_⟩ := hf.entry hi
    obtain ⟨x,hx,_⟩ := (hh i p hp).1.1.entry hji
    refine ⟨x,⟨i,p,hp,hx⟩,?_⟩
    rintro y ⟨k,r,hr,hy⟩
    exact hcoh k r i p hr hp j y x hy hx)
  simp only [hφ] at h
  have hq' : functionOn q D := ⟨B,hq.1⟩
  have hr (i p : M) (hp : graphAt F i p) : groundRestriction p q i := by
    have hpi := (hh i p hp).1.1
    refine ⟨hpi,?_⟩
    intro z hz
    obtain ⟨_,hg⟩ := hpi
    obtain ⟨j,hj,x,_,hpair⟩ := hg.1 z hz
    have hjd := (hd j).mpr ⟨i,hf.domain hp,hj⟩
    exact (graphAt_iff hpair q).mp ((h j hjd x).mpr ⟨i,p,hp,z,hz,hpair⟩)
  refine ⟨q,⟨⟨⟨hq',?_⟩,groundSmallSupport.of_cover hw hi hf hh ?_⟩,hr⟩,?_⟩
  · intro j x hx
    obtain ⟨i,p,hp,hx'⟩ := (h j (hq'.domain hx) x).mp hx
    exact (hh i p hp).1.2 j x hx'
  · rintro j hj ⟨x,hx,hn⟩
    obtain ⟨i,p,hp,hx'⟩ := (h j hj x).mp hx
    exact ⟨i,p,hp,x,hx',hn⟩
  · rintro s ⟨hs,hs'⟩
    apply hs.1.1.ext hq'
    intro j hj x
    obtain ⟨i,hi,hji⟩ := (hd j).mp hj
    obtain ⟨p,hp,_⟩ := hf.entry hi
    exact ((hs' i p hp).at_iff hs.1.1 hji x).symm.trans ((hr i p hp).at_iff hq' hji x)

/-- The chain version only asks for coherence by inclusion of graphs. -/
theorem ground_history_chain (hw : omegaSet w) (hi : embeds I w) (hd : unionSet D I)
    (hf : functionOn F I) (hh : ∀ i p, graphAt F i p → groundHistory p i C w)
    (hord : ∀ i, belongs i I → ordinalSet i)
    (hcoh : ∀ i p k r, graphAt F i p → graphAt F k r → belongs i k → isSubset p r) :
    ∃! q, groundHistory q D C w ∧ ∀ i p, graphAt F i p → groundRestriction p q i := by
  apply ground_history_union hw hi hd hf hh
  intro i p k r hp hr j x y hx hy
  rcases ground_ordinal_compare (hord i (hf.domain hp)) (hord k (hf.domain hr)) with
    hik | rfl | hki
  · exact (hh k r hr).1.1.single (hx.mono (hcoh i p k r hp hr hik)) hy
  · obtain rfl := hf.single hp hr
    exact (hh i p hp).1.1.single hx hy
  · exact (hh i p hp).1.1.single hx (hy.mono (hcoh k r i p hr hp hki))

theorem groundRestriction.nested {a : M} (ha : groundRestriction a q j)
    (hp : groundRestriction p q i) (hq : functionOn q D) (hj : isSubset j i) :
    groundRestriction a p j := by
  refine ⟨ha.1,?_⟩
  intro z hz
  obtain ⟨_,hf⟩ := ha.1
  obtain ⟨k,hk,x,_,hpair⟩ := hf.1 z hz
  exact (graphAt_iff hpair p).mp ((hp.at_iff hq (hj k hk) x).mpr ⟨z,ha.2 z hz,hpair⟩)

/-- Comparison of two histories is detected on any covering family of
transitive subdomains, independently of the size of that family. -/
theorem groundHistoryLE.cover_iff (hp : functionOn p D) (hq : functionOn q D)
    (hd : unionSet D I) (ht : ∀ i, belongs i I → transitiveSet i) :
    groundHistoryLE T D p q ↔ ∀ i, belongs i I → ∀ a b, groundRestriction a p i →
      groundRestriction b q i → groundHistoryLE T i a b := by
  have hsub (i : M) (hi : belongs i I) : isSubset i D :=
    fun j hj => (hd j).mpr ⟨i,hi,hj⟩
  constructor
  · exact fun h i hi _ _ ha hb => h.restrict (hsub i hi) ha hb
  · intro h j hj u x y hu hx hy
    obtain ⟨i,hi,hji⟩ := (hd j).mp hj
    obtain ⟨a,ha,_⟩ := hp.restrict (hsub i hi)
    obtain ⟨b,hb,_⟩ := hq.restrict (hsub i hi)
    exact h i hi a b ha hb j hji u x y (hu.nested ha hp (ht i hi j hji))
      ((ha.at_iff hp hji x).mpr hx) ((hb.at_iff hq hji y).mpr hy)

end Michael.Internal
