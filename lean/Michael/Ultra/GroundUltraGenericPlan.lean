module

public import Michael.Ultra.GroundUltraEdgePlan
public import Michael.Ultra.GroundUltraGenericReading
public import Michael.Forcing.GroundModelTests

/-! # The actual generic contains a condition equipped with the edge plan -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω U w L P R T0 B W t : M} {G : Set M}

theorem GroundGeneric.ultra_edge_plan (hg : GroundGeneric P R G)
    (hw : omegaSet w) (h : groundUltraPresentation w Ω L U P R t)
    (hT0 : T0 ∈ G)
    (hD : groundDecisionTable R T0 w B W)
    (hwidth : ∀ i j q Y, belongs i w → isSuccessor i j → groundDecision R T0 B W i q Y → embeds Y j)
    (hsub : ∀ i e m A q Y r, belongs i w → groundDecision R T0 B W i q Y →
      groundUltraTree Ω w L U r q → graphAt r i e → pairCode e m A → isSubset Y A) :
    ∃ Q T F J, Q ∈ G ∧ groundEdgePlan Ω w L U R T0 B W Q T F J := by
  let φ : Code 9 := exQ <| exQ <| exQ <|
    groundEdgePlanF 0 1 2 3 4 5 6 7 8 9 10 11
  obtain ⟨D,hD'⟩ := ground_separate P φ ![Ω,w,L,U,R,T0,B,W]
  have he (Q : M) : belongs Q D ↔ belongs Q P ∧ ∃ T F J, groundEdgePlan Ω w L U R T0 B W Q T F J := by
    simp only [hD',φ,exQ,BoundedFormula.realize_ex,realize_groundEdgePlan]
    rfl
  have ho := (h.laws hw).1
  obtain ⟨hΩ,_,hu,_,_,hp,hr,_⟩ := h
  obtain ⟨Q,hQ,hd⟩ := hg.local_meet ho.preorder hT0 D (by
    intro T hTp hTle
    obtain ⟨s,hT⟩ := (hp T).mp hTp
    obtain ⟨Q,F,J,hQ,hplan⟩ := hT.edge_plan hw hu.1 hp hr ho.preorder hTle hD hwidth hsub hΩ
    have hQp := (hp Q).mpr ⟨s,hQ⟩
    exact ⟨Q,(hr.at_iff Q T).mpr ⟨hQp,hTp,hplan.sub⟩,(he Q).mpr ⟨hQp,T,F,J,hplan⟩⟩)
  obtain ⟨_,T,F,J,hplan⟩ := (he Q).mp hd
  exact ⟨Q,T,F,J,hQ,hplan⟩

end Michael.Internal
