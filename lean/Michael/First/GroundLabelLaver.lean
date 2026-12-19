module

public import Michael.First.GroundLabelTrim

/-!
# The internal Laver property of the first component

Apply the narrowing theorem to the closed reading relation over the
closure of a terminal family. The new family still passes the test and
its closure is still sparse. Thus the local input to fusion follows
from the axioms of the label order alone.
-/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] {n : ℕ}

def groundLabelCodedReading (R P w B W C x z : M) : Prop :=
  ∃ y, graphAt C z y ∧ groundLabelReading R P w B W x y

def groundLabelCodedReadingF (R P w B W C x z : Fin n) : Code n :=
  exQ (graphAtF C.castSucc z.castSucc (Fin.last n) ⊓ groundLabelReadingF R.castSucc P.castSucc
    w.castSucc B.castSucc W.castSucc x.castSucc (Fin.last n))

theorem realize_groundLabelCodedReading (R P w B W C x z : Fin n) (env : Empty → M) (vec : Fin n → M) :
    (groundLabelCodedReadingF R P w B W C x z).Realize env vec ↔ groundLabelCodedReading (vec R)
      (vec P) (vec w) (vec B) (vec W) (vec C) (vec x) (vec z) := by
  simp only [groundLabelCodedReadingF, groundLabelCodedReading, exQ, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_graphAt, realize_groundLabelReading, Fin.snoc_last,
    Fin.snoc_castSucc]

variable [M ⊨ ZFC.theory] {w X A d D R P B W E C S Q U : M}

theorem groundLabelOrder.reading_colors (L : groundLabelOrder w A d X D R)
    (hp : belongs P D) (ht : groundDecisionTable R P w B W)
    (hf : groundFiniteRows R P w B W) :
    ∃ E C, groundLabelColors w X B E C ∧
      ∀ x y, groundLabelReading R P w B W x y → ∃ z, belongs z X ∧ graphAt C z y := by
  obtain ⟨E,hE,he⟩ := ground_uniformize w
    (groundPossibilitiesF 0 1 2 3 4 5) ![R,P,B,W] (by
      intro i _
      simp only [realize_groundPossibilities]
      exact (ground_possibilities R P B W i).exists)
  simp only [realize_groundPossibilities] at he
  change ∀ i V, graphAt E i V → groundPossibilities R P B W i V at he
  have ha : groundLabelAlphabet w B E := by
    refine ⟨hE,?_⟩
    intro i V hV
    have hi := hE.domain hV
    obtain ⟨r,a,_,hr⟩ := (ht i hi).2 P (L.order.1 _ hp)
    have hv := he i V hV
    exact ⟨hv.subset,hf i hi V hv,a,(hv a).mpr ⟨r,hr⟩⟩
  obtain ⟨C,hC⟩ := ha.colors L.1.1 L.1.labels
  exact ⟨E,C,hC,fun _ _ h => hC.onto _
    ⟨h.2.1.1,fun _ _ _ hy hV => (he _ _ hV _).mpr (h.2.1.2 _ _ hy)⟩⟩

theorem groundLabelOrder.reading_trial (L : groundLabelOrder w A d X D R)
    (hp : belongs P D) (hC : groundLabelColors w X B E C) (W : M) :
    ∃ S, groundLabelSectionClosed w X S P ∧ ∀ x z, belongs x X → belongs z X →
      (atomLookup S P x z ↔ groundLabelCodedReading R P w B W C x z) := by
  let φ : Code 8 := exQ (exQ (pairCodeF 7 8 9 ⊓ groundLabelCodedReadingF 0 1 2 3 4 5 8 9))
  obtain ⟨S,hS⟩ := ground_definable_ternary D X X φ ![R,P,w,B,W,C]
    (fun _ => groundLabelCodedReading R P w B W C) (by
      intro p a
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_pairCode,
        realize_groundLabelCodedReading]
      rfl)
  have hs (x z : M) (hx : belongs x X) (hz : belongs z X) :
      atomLookup S P x z ↔ groundLabelCodedReading R P w B W C x z :=
    ⟨fun h => ((hS _ _ _).mp h).2.2.2,fun h => (hS _ _ _).mpr ⟨hp,hx,hz,h⟩⟩
  refine ⟨S,?_,hs⟩
  intro x z hx hz happ
  obtain ⟨y,hy,_⟩ := hC.graph.entry hz
  refine (hs _ _ hx hz).mpr ⟨y,hy,groundLabelReading.closed L.1
    (((L.2.1 _).mp hp).1) hx (hC.word _ _ hy).1 ?_⟩
  intro m hm
  obtain ⟨u,v,hu,hv,hR,hxu,hzv⟩ := happ _ hm
  obtain ⟨y',hy',hread⟩ := (hs _ _ hu hv).mp hR
  exact ⟨u,y',hread,hxu,hC.same _ _ _ _ m hzv hy hy'⟩

omit [M ⊨ ZFC.theory] in
theorem groundLabelSparse.subclosure (h : groundLabelSparse w A d X S)
    (hs : isSubset S X) (hh : groundLabelHull w X S Q) (hu : isSubset U Q) :
    groundLabelSparse w A d X U := by
  intro V hv hlim
  apply h V hv
  intro x hx
  obtain ⟨hx',ha⟩ := hlim _ hx
  apply (hh x).mp
  apply (hh.closed hs).2 x hx'
  intro s hfin hsub
  obtain ⟨y,hy,hs'⟩ := ha _ hfin hsub
  exact ⟨y,hu _ hy,hs'⟩

theorem groundLabelOrder.narrow (L : groundLabelOrder w A d X D R) :
    groundLabelNarrow w A d X D R := by
  intro P hp B W ht hf g v hg hv
  have hP := (L.2.1 _).mp hp
  obtain ⟨E,C,hC,hcode⟩ := L.reading_colors hp ht hf
  obtain ⟨S,hS,he⟩ := L.reading_trial hp hC W
  obtain ⟨V,hV⟩ := hP.center L.1 hv.1 hv.2
  obtain ⟨Q,hQ,_⟩ := ground_label_hull w X V
  have hvx : isSubset V X := fun _ h => hP.1.1 _ (hV.1 _ h)
  have hqp := hQ.minimal hP.1 hV.1
  have hclosed := hQ.closed hvx
  have htotal : groundLabelTotal X S P Q := by
    intro x hx
    obtain ⟨y,hy⟩ := L.reading hp ht hf (hqp _ hx)
    obtain ⟨z,hz,hzy⟩ := hcode _ _ hy
    exact ⟨z,hz,(he _ _ (hclosed.1 _ hx) hz).mpr ⟨y,hzy,hy⟩⟩
  have htest := hV.2.1.mono (hQ.contains hvx)
  obtain ⟨I,hI,U,htU,hu⟩ := L.1.selective hC hS hv.1 Q hclosed htotal htest g hg
  have huq : isSubset U Q := fun _ h => (hu _ h).1
  refine ⟨U,I,⟨fun _ h => hqp _ (huq _ h),htU,hV.2.2.subclosure hvx hQ huq⟩,hI,?_⟩
  intro x hx
  obtain ⟨hx',z,hz,hs,y,hy,hcov⟩ := hu x hx
  obtain ⟨y',hy',hread⟩ := (he _ _ (hclosed.1 _ hx') hz).mp hs
  obtain rfl := hC.graph.single hy hy'
  exact ⟨y,hread,hcov⟩

/-- The ordered set of closed rich families of labels has the Laver property in M. -/
theorem groundLabelOrder.laver (L : groundLabelOrder w A d X D R) :
    groundLaver D R w :=
  L.narrow.laver L

end Michael.Internal
