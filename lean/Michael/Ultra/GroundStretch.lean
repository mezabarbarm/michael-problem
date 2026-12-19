module

public import Michael.Ultra.GroundColorCells

/-!
# Extending a family of requests above a real

For each request, keep its prescribed prefix and replace the rest by
the same nondecreasing majorant. The majorant is chosen above every
original request in the finite family.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}
variable {w l G H P T y x g u : M}

def groundSameTail (u y l : M) : Prop :=
  ∀ i a, ¬ belongs i l → graphAt u i a → graphAt y i a

def groundSameTailF (u y l : Fin n) : Code n :=
  let i := (Fin.last n).castSucc
  let a := Fin.last (n+1)
  allQ (allQ (impQ (notQ (belongsF i l.castSucc.castSucc))
    (impQ (graphAtF u.castSucc.castSucc i a) (graphAtF y.castSucc.castSucc i a))))

theorem realize_groundSameTail (u y l : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundSameTailF u y l).Realize e z ↔ groundSameTail (z u) (z y) (z l) := by
  simp only [groundSameTailF,groundSameTail,allQ,impQ,notQ,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,BoundedFormula.realize_not,realize_belongs,realize_graphAt,
    Fin.snoc_last,Fin.snoc_castSucc]

def groundRequestWords (l G P : M) : Prop :=
  ∀ t, belongs t P ↔ ∃ g, belongs g G ∧ groundRestriction t g l

def groundRequestWordsF (l G P : Fin n) : Code n :=
  allQ (iffQ (belongsF (Fin.last n) P.castSucc)
    (exQ (belongsF (Fin.last (n+1)) G.castSucc.castSucc ⊓
      groundRestrictionF (Fin.last n).castSucc (Fin.last (n+1)) l.castSucc.castSucc)))

theorem realize_groundRequestWords (l G P : Fin n) (e : Empty → M) (z : Fin n → M) :
    (groundRequestWordsF l G P).Realize e z ↔ groundRequestWords (z l) (z G) (z P) := by
  simp only [groundRequestWordsF,groundRequestWords,allQ,iffQ,exQ,BoundedFormula.realize_all,
    BoundedFormula.realize_iff,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    realize_belongs,realize_groundRestriction,Fin.snoc_last,Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory]

theorem groundMonPlus.stretch (hg : groundMonPlus w g) (hw : omegaSet w)
    (hl : belongs l w) (hy : groundMonPlus w y) (hyx : groundUltraAbove y g) :
    ∃ u, groundMonPlus w u ∧ samePrefix u g l ∧ groundSameTail u y l := by
  let φ : Code 5 := impQ (belongsF 3 0) (graphAtF 1 3 4) ⊓
    impQ (notQ (belongsF 3 0)) (graphAtF 2 3 4)
  obtain ⟨u,hu,hu'⟩ := ground_uniformize w φ ![l,g,y] (by
    intro i hi
    simp only [φ,impQ,notQ,BoundedFormula.realize_imp,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt]
    by_cases h : belongs i l
    · obtain ⟨a,_,hia,_⟩ := hg.1.2 i hi
      exact ⟨a,fun _ => hia,fun h' => (h' h).elim⟩
    · obtain ⟨a,_,hia,_⟩ := hy.1.2 i hi
      exact ⟨a,fun h' => (h h').elim,fun _ => hia⟩)
  have eq (i a : M) (ha : graphAt u i a) : (belongs i l → graphAt g i a) ∧
      (¬belongs i l → graphAt y i a) := by
    have h := hu' i a ha
    simp only [φ,impQ,notQ,BoundedFormula.realize_imp,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,realize_belongs,realize_graphAt] at h
    exact h
  refine ⟨u,⟨hu.bounded_by ?_,?_,?_⟩,?_,fun i a h ha => (eq i a ha).2 h⟩
  · intro i a ha
    by_cases h : belongs i l
    · exact hg.1.value (hu.domain ha) ((eq i a ha).1 h)
    · exact hy.1.value (hu.domain ha) ((eq i a ha).2 h)
  · intro i j a b hij ha hb
    by_cases hj : belongs j l
    · exact hg.2.1 i j a b hij ((eq i a ha).1 ((hw.member_ordinal hl).1 j hj i hij))
        ((eq j b hb).1 hj)
    have hbj := (eq j b hb).2 hj
    by_cases hi : belongs i l
    · obtain ⟨z,_,hiz,_⟩ := hy.1.2 i (hu.domain ha)
      exact fun p hp => hy.2.1 i j z b hij hiz hbj p
        (hyx i a z ((eq i a ha).1 hi) hiz p hp)
    exact hy.2.1 i j a b hij ((eq i a ha).2 hi) hbj
  · intro i a ha
    by_cases hi : belongs i l
    · exact hg.2.2 i a ((eq i a ha).1 hi)
    · exact hy.2.2 i a ((eq i a ha).2 hi)
  · intro i hi a
    refine ⟨fun h => (eq i a h).1 hi,fun h => ?_⟩
    obtain ⟨d,hd,_⟩ := hu.entry (hw.transitive l hl i hi)
    exact hg.1.single (hu.domain hd) ((eq i d hd).1 hi) h ▸ hd

theorem ground_stretch (hw : omegaSet w) (hl : belongs l w)
    (hG : groundFinite G w) (hne : ¬isEmptySet G)
    (hreq : ∀ g, belongs g G → groundMonPlus w g) (hx : functionGraph x w w) :
    ∃ y H, groundMonPlus w y ∧ groundUltraAbove y x ∧ groundFinite H w ∧ ¬isEmptySet H ∧
      (∀ u, belongs u H → groundMonPlus w u ∧ groundSameTail u y l ∧
        ∃ g, belongs g G ∧ samePrefix u g l) ∧
      (∀ g, belongs g G → ∃ u, belongs u H ∧ samePrefix u g l) := by
  obtain ⟨b,hb,hb'⟩ := ground_finite_baire_bound hw hG (fun g h => (hreq g h).1)
  obtain ⟨y,hy,hyx,hyb⟩ := ground_pair_envelope hw hx hb
  let φ : Code 5 := groundMonPlusF 0 4 ⊓ (samePrefixF 4 3 1 ⊓ groundSameTailF 4 2 1)
  obtain ⟨F,hF,hF'⟩ := ground_uniformize G φ ![w,l,y] (by
    intro g hg
    simp only [φ,BoundedFormula.realize_inf,realize_groundMonPlus,realize_samePrefix,
      realize_groundSameTail]
    exact (hreq g hg).stretch hw hl hy (hyb.cancel (hb' g hg) hb
      (fun _ _ h => (show functionOn g w from ⟨w,(hreq g hg).1⟩).domain h)))
  have eq (g u : M) (hu : graphAt F g u) :
      groundMonPlus w u ∧ samePrefix u g l ∧ groundSameTail u y l := by
    have h := hF' g u hu
    simp only [φ,BoundedFormula.realize_inf,realize_groundMonPlus,realize_samePrefix,
      realize_groundSameTail] at h
    exact h
  obtain ⟨H,hH,_⟩ := hF.range
  refine ⟨y,H,hy,hyx,hG.image (hF.onto hH),?_,?_,?_⟩
  · intro h
    apply hne
    intro g hg
    obtain ⟨u,hu,_⟩ := hF.entry hg
    exact h u ((hH u).mpr ⟨g,hu⟩)
  · intro u hu
    obtain ⟨g,hgu⟩ := (hH u).mp hu
    have ht := eq g u hgu
    exact ⟨ht.1,ht.2.2,g,hF.domain hgu,ht.2.1⟩
  · intro g hg
    obtain ⟨u,hgu,_⟩ := hF.entry hg
    exact ⟨u,(hH u).mpr ⟨g,hgu⟩,(eq g u hgu).2.1⟩

theorem ground_request_words (hw : omegaSet w) (hl : belongs l w)
    (hG : groundFinite G w) (hreq : ∀ g, belongs g G → groundMonPlus w g)
    (ht : groundSequences T w w) :
    ∃ P, groundRequestWords l G P ∧ isSubset P T ∧ groundFinite P w := by
  obtain ⟨P,F,hF,hF'⟩ := ground_function G (groundRestrictionF 2 1 0) ![l] (by
    intro g hg
    simp only [realize_groundRestriction]
    exact (show functionOn g w from ⟨w,(hreq g hg).1⟩).restrict (hw.transitive l hl))
  simp only [realize_groundRestriction] at hF'
  have hp (t : M) : belongs t P ↔ ∃ g, belongs g G ∧ groundRestriction t g l := by
    constructor
    · intro h
      obtain ⟨g,hg,hgt⟩ := hF.2 t h
      exact ⟨g,hg,(hF' g hg t).mp hgt⟩
    · rintro ⟨g,hg,hgt⟩
      exact hF.1.value hg ((hF' g hg t).mpr hgt)
  refine ⟨P,hp,?_,hG.image hF⟩
  intro t ht'
  obtain ⟨g,hg,hgt⟩ := (hp t).mp ht'
  obtain ⟨s,hs,hs'⟩ := (hreq g hg).1.prefix (hw.transitive l hl)
  obtain rfl := hgt.unique ⟨w,(hreq g hg).1⟩ hs'
  exact (ht t).mpr ⟨l,hl,hs⟩

theorem groundRequestWords.match_prefix (hp : groundRequestWords l G P)
    (hq : groundRequestWords l H P) (hw : omegaSet w) (hl : belongs l w)
    (hreq : ∀ u, belongs u H → groundMonPlus w u)
    (hg : belongs g G) (hgf : functionGraph g w w) :
    ∃ u, belongs u H ∧ samePrefix g u l := by
  obtain ⟨t,_,ht⟩ := hgf.prefix (hw.transitive l hl)
  obtain ⟨u,hu,htu⟩ := (hq t).mp ((hp t).mpr ⟨g,hg,ht⟩)
  exact ⟨u,hu,fun i hi a => (ht.at_iff ⟨w,hgf⟩ hi a).symm.trans
    (htu.at_iff ⟨w,(hreq u hu).1⟩ hi a)⟩

end Michael.Internal
