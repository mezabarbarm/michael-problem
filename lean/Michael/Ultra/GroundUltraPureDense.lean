module

public import Michael.Ultra.GroundTreeStable

/-! # Internal pure decision, in the form of dense agreement below the new tree -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language
namespace Michael.Internal
universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {Ω U w L P R T B W i s v A : M}

theorem groundUltraTree.pure_dense (hT : groundUltraTree Ω w L U s T)
    (hw : omegaSet w) (hu : ultrafilterOn Ω U)
    (hp : groundUltraTrees Ω w L U P) (hr : groundInclusionOrder P R)
    (hd : groundDecisionRow R T B W i) (hA : groundPossibilities R T B W i A) (hAf : groundFinite A w)
    (hR : preorderOn P R) (hv : belongs v T) :
    ∃ Q y, groundUltraTree Ω w L U v Q ∧ isSubset Q T ∧ belongs y B ∧
      ∀ p, graphAt R p Q → ∃ q, graphAt R q p ∧ groundDecision R T B W i q y := by
  obtain ⟨y,hy,hyr⟩ := hT.reach hw hu hp hr hd hA hAf hv
  obtain ⟨H,hH⟩ := ground_separate T (groundTreeReachF 0 1 2 3 4 5 6 7 8)
    ![Ω,U,R,T,B,W,i,y]
  simp only [realize_groundTreeReach] at hH
  have hsub : isSubset H T := fun u hu => ((hH u).mp hu).1
  have hkeep : groundSustained Ω U H := by
    intro t ht
    obtain ⟨htT,hy⟩ := (hH t).mp ht
    obtain ⟨E,hE,he⟩ := hy.split hT htT hp hr hu
    exact ⟨E,hE,fun e he' => by
      obtain ⟨x,hx,hxt,hxy⟩ := he e he'
      exact ⟨x,hx,(hH x).mpr ⟨hxt,hxy⟩⟩⟩
  obtain ⟨Q,hQ,hQH⟩ := hT.core hw hsub hkeep ((hH v).mpr ⟨hv,hyr⟩)
  have hh : isSubset Q T := fun x hx => hsub x (hQH x hx)
  have hQT := (hr.at_iff Q T).mpr ⟨(hp Q).mpr ⟨v,hQ⟩,(hp T).mpr ⟨s,hT⟩,hh⟩
  have hyB : belongs y B := by
    obtain ⟨p,hp⟩ := (hA y).mp hy
    exact hp.2.1
  refine ⟨Q,y,hQ,hh,hyB,?_⟩
  intro p hpQ
  obtain ⟨q,z,hqp,hz⟩ := hd.2 p (hR.2.2 _ _ _ hpQ hQT)
  have hqQ := hR.2.2 _ _ _ hqp hpQ
  obtain ⟨hqP,_,hsubq⟩ := (hr.at_iff q Q).mp hqQ
  obtain ⟨t,ht⟩ := (hp q).mp hqP
  have htQ := hsubq t ht.1
  have heq := ((hH t).mp (hQH t htQ)).2.agree ⟨q,hz,ht.1⟩ hp hr hu hd
  change y = z at heq
  exact ⟨q,hqp,heq.symm ▸ hz⟩

end Michael.Internal
