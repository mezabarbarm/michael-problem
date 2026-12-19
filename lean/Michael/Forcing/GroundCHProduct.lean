module

public import Michael.Forcing.GroundHartogs
public import Michael.Forcing.GroundProduct
public import Michael.Forcing.GroundDoubling

/-!
# Pairing the indices for a lottery of bounded iterands

Interleave the two subsets of the internal natural numbers on even
and odd indices. CH transports this injection to the square of ω₁.
-/

@[expose] public section
set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {w d X Y Z P K D : M}

def groundInterleave (w d X Y Z : M) : Prop :=
  ∀ z, belongs z Z ↔ belongs z w ∧ ((∃ i, belongs i X ∧ graphAt d i z) ∨
    ∃ j b, belongs j Y ∧ graphAt d j b ∧ isSuccessor b z)

def groundInterleaveBody : Code 6 :=
  exQ (belongsF 6 2 ⊓ graphAtF 1 6 5) ⊔
    exQ (exQ (belongsF 6 3 ⊓ (graphAtF 1 6 7 ⊓ isSuccessorF 7 5)))

def groundInterleaveStep : Code 5 :=
  allQ (iffQ (belongsF 5 4) (belongsF 5 0 ⊓ groundInterleaveBody))

theorem realize_groundInterleaveStep (w d X Y Z : M) :
    groundStep groundInterleaveStep ![w,d] X Y Z ↔ groundInterleave w d X Y Z := by
  simp only [groundStep,groundInterleaveStep,groundInterleaveBody,groundInterleave,
    allQ,exQ,iffQ,BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_iff,BoundedFormula.realize_inf,BoundedFormula.realize_sup,
    realize_belongs,realize_graphAt,realize_isSuccessor]
  rfl

variable [M ⊨ ZFC.theory]

theorem ground_interleave (w d X Y : M) : ∃! Z, groundInterleave w d X Y Z := by
  obtain ⟨Z,hZ⟩ := ground_separate w groundInterleaveBody ![w,d,X,Y,w]
  have hz : groundInterleave w d X Y Z := by
    intro z
    simp only [hZ,groundInterleaveBody,exQ,BoundedFormula.realize_ex,
      BoundedFormula.realize_inf,BoundedFormula.realize_sup,realize_belongs,
      realize_graphAt,realize_isSuccessor]
    rfl
  exact ⟨Z,hz,fun E he => extensionality fun z => (he z).trans (hz z).symm⟩

theorem groundInterleave.even (h : groundInterleave w d X Y Z)
    (hw : omegaSet w) (hd : groundDoubling w d) (hx : isSubset X w) (hy : isSubset Y w)
    (i : M) : belongs i X ↔ belongs i w ∧ ∃ z, graphAt d i z ∧ belongs z Z := by
  constructor
  · intro hi
    obtain ⟨z,hz,he,_⟩ := hd.1.2 i (hx _ hi)
    exact ⟨hx _ hi,z,he,(h z).mpr ⟨hz,.inl ⟨i,hi,he⟩⟩⟩
  · rintro ⟨hi,z,he,hz⟩
    rcases ((h z).mp hz).2 with ⟨j,hj,hjz⟩ | ⟨j,b,hj,hjb,hbz⟩
    · exact (hd.injective hw).2 _ _ _ ⟨hjz,he⟩ ▸ hj
    · exact (hd.even_ne_odd hw hi (hy _ hj) he hjb hbz rfl).elim

theorem groundInterleave.odd (h : groundInterleave w d X Y Z)
    (hw : omegaSet w) (hd : groundDoubling w d) (hx : isSubset X w) (hy : isSubset Y w)
    (i : M) : belongs i Y ↔ belongs i w ∧ ∃ b z, graphAt d i b ∧ isSuccessor b z ∧ belongs z Z := by
  constructor
  · intro hi
    obtain ⟨b,hb,he,_⟩ := hd.1.2 i (hy _ hi)
    obtain ⟨z,hz,hs⟩ := hw.1.2 b hb
    exact ⟨hy _ hi,b,z,he,hs,(h z).mpr ⟨hz,.inr ⟨i,b,hi,he,hs⟩⟩⟩
  · rintro ⟨hi,b,z,he,hs,hz⟩
    rcases ((h z).mp hz).2 with ⟨j,hj,hjz⟩ | ⟨j,c,hj,hjc,hcz⟩
    · exact (hd.even_ne_odd hw (hx _ hj) hi hjz he hs rfl).elim
    · have hbe := hw.member_ordinal (hd.1.value hi he)
      have hce := hw.member_ordinal (hd.1.value (hy _ hj) hjc)
      obtain rfl := isSuccessor.injective hbe hce hs hcz
      exact (hd.injective hw).2 _ _ _ ⟨hjc,he⟩ ▸ hj

theorem ground_powerset_square (hw : omegaSet w) (hP : powerSet P w)
    (hD : groundProduct D P P) : embeds D P := by
  obtain ⟨d,hd⟩ := ground_doubling hw
  refine hD.injection P groundInterleaveStep ![w,d] (groundInterleave w d)
    (realize_groundInterleaveStep w d) (fun x _ y _ => ground_interleave w d x y)
    (fun _ _ _ _ z h => (hP z).mpr (fun i hi => ((h i).mp hi).1)) ?_
  intro x hx y hy a ha b hb z h h'
  have he := h.even hw hd ((hP x).mp hx) ((hP y).mp hy)
  have he' := h'.even hw hd ((hP a).mp ha) ((hP b).mp hb)
  have ho := h.odd hw hd ((hP x).mp hx) ((hP y).mp hy)
  have ho' := h'.odd hw hd ((hP a).mp ha) ((hP b).mp hb)
  exact ⟨extensionality fun i => (he i).trans (he' i).symm,
    extensionality fun i => (ho i).trans (ho' i).symm⟩

/-- The two size bounds supplied by internal CH suffice to pack two
indices into a single element of K. -/
theorem ground_ch_square (hw : omegaSet w) (hP : powerSet P w)
    (hKP : embeds K P) (hPK : embeds P K) (hD : groundProduct D K K) : embeds D K := by
  obtain ⟨E,hE,_⟩ := ground_product P P
  exact (hD.embeds hE hKP hKP).trans ((ground_powerset_square hw hP hE).trans hPK)

end Michael.Internal
