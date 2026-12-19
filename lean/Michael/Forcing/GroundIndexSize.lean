module

public import Michael.Forcing.GroundCHProduct
public import Michael.Forcing.GroundCountableUnion

/-!
# Index bounds and regularity for the Michael iteration

A set with two distinct elements and room for its own square can
absorb an extra point and a union indexed by a set of at most that
size. Its Hartogs ordinal therefore bounds the range of every internal
family of smaller ordinals indexed by such a set.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {A I D F K P w κ x : M}

def groundIndexSize (K : M) : Prop :=
  (∃ a b, belongs a K ∧ belongs b K ∧ a ≠ b) ∧
    ∃ W, groundProduct W K K ∧ embeds W K

/-- Strict upper bounds for internal families indexed by smaller ordinals. -/
def groundRegularCardinal (κ : M) : Prop :=
  cardinalSet κ ∧ ∀ I, belongs I κ → ∀ F, functionGraph F I κ →
    ∃ b, belongs b κ ∧ ∀ i y, graphAt F i y → belongs y b

variable [M ⊨ ZFC.theory]

omit [M ⊨ ZFC.theory] in
theorem omegaSet.two (hw : omegaSet w) : ∃ a b, belongs a w ∧ belongs b w ∧ a ≠ b := by
  obtain ⟨a,ha,he⟩ := hw.1.1
  obtain ⟨b,hb,hs⟩ := hw.1.2 a ha
  exact ⟨a,b,ha,hb,fun eq => he a (eq.symm ▸ (hs a).mpr (.inr rfl))⟩

theorem omegaSet.indexSize (hw : omegaSet w) : groundIndexSize w := by
  obtain ⟨W,hW,_⟩ := ground_product w w
  exact ⟨hw.two,W,hW,embeds_pairs_omega hw (fun p hp => (hW p).mp hp)⟩

theorem groundHartogs.indexSize (hK : groundHartogs w K) (hw : omegaSet w)
    (hP : powerSet P w) (hKP : embeds K P) (hPK : embeds P K) : groundIndexSize K := by
  obtain ⟨a,b,ha,hb,hne⟩ := hw.two
  have hsub := hK.cardinal.1.1 _ (hK.above hw.ordinal)
  obtain ⟨W,hW,_⟩ := ground_product K K
  exact ⟨⟨a,b,hsub a ha,hsub b hb,hne⟩,W,hW,ground_ch_square hw hP hKP hPK hW⟩

theorem groundIndexSize.union (hK : groundIndexSize K) (hi : embeds I K)
    (hF : functionOn F I) (hc : ∀ i, belongs i I → ∀ A, graphAt F i A → embeds A K)
    (hD : ∀ x, belongs x D → ∃ i, belongs i I ∧ ∃ A, graphAt F i A ∧ belongs x A) :
    embeds D K := by
  obtain ⟨W,hW,hw⟩ := hK.2
  exact embeds_indexed_union hW hw hi hF hc hD

/-- The new point is tagged with a different first coordinate. -/
theorem groundIndexSize.adjoin (hK : groundIndexSize K) (ha : embeds A K)
    (hD : ∀ y, belongs y D → belongs y A ∨ y = x) : embeds D K := by
  obtain ⟨⟨a,b,haK,hbK,hne⟩,W,hW,hw⟩ := hK
  obtain ⟨f,hf,hi⟩ := ha
  apply embeds.trans _ hw
  let r := fun y p => (y = x ∧ pairCode p a a) ∨
    (y ≠ x ∧ ∃ z, graphAt f y z ∧ pairCode p b z)
  refine ground_injection D W ((sameF 4 0 ⊓ pairCodeF 5 1 1) ⊔
    (notQ (sameF 4 0) ⊓ exQ (graphAtF 3 4 6 ⊓ pairCodeF 5 2 6))) ![x,a,b,f] r ?_ ?_ ?_ ?_
  · intro y p
    simp only [exQ,notQ,BoundedFormula.realize_ex,BoundedFormula.realize_not,
      BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_same,
      realize_graphAt,realize_pairCode]
    rfl
  · intro y hy
    by_cases he : y = x
    · obtain ⟨p,hp⟩ := pairCode_exists a a
      refine ⟨p,.inl ⟨he,hp⟩,?_⟩
      rintro q (⟨_,hq⟩|⟨hn,_⟩)
      · exact hq.unique hp
      · exact (hn he).elim
    obtain ⟨z,_,hz,hu⟩ := hf.2 y ((hD _ hy).resolve_right he)
    obtain ⟨p,hp⟩ := pairCode_exists b z
    refine ⟨p,.inr ⟨he,z,hz,hp⟩,?_⟩
    rintro q (⟨e,_⟩|⟨_,t,ht,hq⟩)
    · exact (he e).elim
    · obtain rfl := hu t ht
      exact hq.unique hp
  · rintro y hy p (⟨_,hp⟩|⟨hn,z,hz,hp⟩)
    · exact (hW _).mpr ⟨a,haK,a,haK,hp⟩
    · exact (hW _).mpr ⟨b,hbK,z,hf.value ((hD _ hy).resolve_right hn) hz,hp⟩
  · rintro y _ y' _ p (⟨e,hp⟩|⟨_,z,hz,hp⟩) (⟨e',hp'⟩|⟨_,z',hz',hp'⟩)
    · exact e.trans e'.symm
    · exact (hne (hp.inj hp').1).elim
    · exact (hne (hp'.inj hp).1).elim
    · obtain rfl := (hp.inj hp').2
      exact hi _ _ _ ⟨hz,hz'⟩

theorem groundHartogs.limit (h : groundHartogs K κ) (hK : groundIndexSize K)
    {y : M} (hx : belongs x κ) (hy : isSuccessor x y) : belongs y κ :=
  (h.mem_iff (hy.ordinal (h.cardinal.1.member hx))).mpr
    (hK.adjoin (h.small _ hx) (fun t ht => (hy t).mp ht))

/-- This version permits any small internal index set, including a
family of supports whose elements are not ordinals. -/
theorem groundHartogs.bounded (h : groundHartogs K κ) (hK : groundIndexSize K)
    (hI : embeds I K) (hF : functionGraph F I κ) :
    ∃ b, belongs b κ ∧ ∀ i y, graphAt F i y → belongs y b := by
  have hf : functionOn F I := ⟨κ,hF⟩
  obtain ⟨Y,hY,_⟩ := hf.range
  obtain ⟨U,hU⟩ := ground_union Y
  have small : embeds U K := by
    refine hK.union hI hf (fun i hi y he => h.small y (hF.value hi he)) ?_
    intro x hx
    obtain ⟨y,hy,hxy⟩ := (hU _).mp hx
    obtain ⟨i,hi⟩ := (hY y).mp hy
    exact ⟨i,hf.domain hi,y,hi,hxy⟩
  have ord (y : M) (hy : belongs y Y) : ordinalSet y := by
    obtain ⟨i,hi⟩ := (hY y).mp hy
    exact h.cardinal.1.member (hF.value (hf.domain hi) hi)
  have hu : ordinalSet U := by
    constructor
    · intro x hx z hz
      obtain ⟨y,hy,hxy⟩ := (hU _).mp hx
      exact (hU _).mpr ⟨y,hy,(ord _ hy).1 _ hxy _ hz⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := (hU _).mp hx
      exact (ord _ hy).2 x hxy
  obtain ⟨b,hb⟩ := ground_successor U
  refine ⟨b,h.limit hK ((h.mem_iff hu).mpr small) hb,fun i y hi => ?_⟩
  have hy := (hY _).mpr ⟨i,hi⟩
  apply (hb y).mpr
  rcases ground_ordinal_compare (ord _ hy) hu with e | e | e
  · exact .inl e
  · exact .inr e
  · exact (ground_not_self U ((hU _).mpr ⟨y,hy,e⟩)).elim

theorem groundHartogs.regular (h : groundHartogs K κ) (hK : groundIndexSize K) :
    groundRegularCardinal κ :=
  ⟨h.cardinal,fun I hi _ hf => h.bounded hK (h.small I hi) hf⟩

end Michael.Internal
