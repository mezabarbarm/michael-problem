module

public import Michael.Forcing.GroundProjection
public import Michael.Forcing.GroundModelTests

/-!
# Ground dense sets stay dense in the quotient over a restriction

The image of a dense set *below the given remainder* is an internal
set dense below its projection. The needed density is local; the
statement neither constructs a tail presentation nor assumes Laver.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {F S L P R D p a : M} {G : Set M}

theorem GroundProjection.dense_trace_below (hF : GroundProjection F S L P R)
    (hL : preorderOn S L) (hD : groundDense S L D)
    (hpa : graphAt F p a) :
    ∃ E, (∀ b, belongs b E ↔ belongs b P ∧
      ∃ q, belongs q D ∧ graphAt L q p ∧ graphAt F q b) ∧
      ∀ b, belongs b P → graphAt R b a → ∃ c, graphAt R c b ∧ belongs c E := by
  let φ : Code 5 := exQ (belongsF 5 0 ⊓ (graphAtF 1 5 2 ⊓ graphAtF 3 5 4))
  obtain ⟨E,hE⟩ := ground_separate P φ ![D,L,p,F]
  have he (b : M) : belongs b E ↔ belongs b P ∧
      ∃ q, belongs q D ∧ graphAt L q p ∧ graphAt F q b := by
    simp only [hE,φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_belongs,realize_graphAt]
    rfl
  refine ⟨E,he,?_⟩
  intro b _ hba
  obtain ⟨q,hqp,hqb⟩ := hF.lift hpa hba
  obtain ⟨r,hrD,hrq⟩ := hD.2 q (hL.2.1 _ _ hqp).1
  obtain ⟨c,hc,hrc,_⟩ := hF.graph.2 r (hL.2.1 _ _ hrq).1
  exact ⟨c,hF.mono hrc hqb hrq,(he c).mpr ⟨hc,r,hrD,hL.2.2 _ _ _ hrq hqp,hrc⟩⟩

theorem GroundProjection.dense_in_fiber (hF : GroundProjection F S L P R)
    (hL : preorderOn S L) (hR : preorderOn P R) (hD : groundDense S L D)
    (hG : GroundGeneric P R G) (hpa : graphAt F p a) (ha : a ∈ G) :
    ∃ q b, belongs q D ∧ graphAt L q p ∧ graphAt F q b ∧ b ∈ G := by
  obtain ⟨E,hE,he⟩ := hF.dense_trace_below hL hD hpa
  obtain ⟨b,hbG,hbE⟩ := hG.local_meet hR ha E he
  obtain ⟨_,q,hqd,hqp,hqb⟩ := (hE b).mp hbE
  exact ⟨q,b,hqd,hqp,hqb,hbG⟩

end Michael.Internal
