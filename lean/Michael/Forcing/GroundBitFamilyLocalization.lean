module

public import Michael.Forcing.GroundStageFamilies

/-! # A common internal support bound for a small family of bit tables -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {P R T C w B K κ I X Y : M}

theorem groundIndexSystem.bit_family_localize (h : groundIndexSystem w B K κ I C)
    (ht : groundRules T κ C w) (hh : groundHistories P κ C w)
    (hr : groundHistoryOrder R P T κ) (ho : preorderOn P R)
    (hc : groundChainBound P R K) (hX : embeds X K) (hY : embeds Y K)
    (hv : ∀ V, belongs V Y → groundBits P R X V) :
    ∃ i, belongs i κ ∧ ∀ V, belongs V Y → groundAtBits P i V := by
  obtain ⟨D,hD,_⟩ := ground_product Y X
  let φ : Code 2 := exQ (exQ (pairCodeF 0 2 3 ⊓ graphAtF 2 3 1))
  have eq (p A : M) : φ.Realize default (Fin.snoc (Fin.snoc (default : Fin 0 → M) p) A) ↔
      ∃ V x, pairCode p V x ∧ graphAt V x A := by
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      realize_pairCode,realize_graphAt]
    rfl
  obtain ⟨E,F,hF,he⟩ := ground_function D φ (default : Fin 0 → M) (by
    intro p hp
    obtain ⟨V,hV,x,hx,hpair⟩ := (hD p).mp hp
    obtain ⟨A,hA,hu⟩ := (hv V hV).1.entry hx
    refine ⟨A,(eq p A).mpr ⟨V,x,hpair,hA⟩,?_⟩
    intro A' hA'
    obtain ⟨V',x',hpair',hxA'⟩ := (eq p A').mp hA'
    obtain ⟨rfl,rfl⟩ := hpair'.inj hpair
    exact hu A' hxA')
  simp only [eq] at he
  have hEK : embeds E K := hF.reverse.trans (h.size.product hY hX hD)
  have hreg : ∀ A, belongs A E → groundRegular P R A := by
    intro A hA
    obtain ⟨p,hp,hpA⟩ := hF.2 A hA
    obtain ⟨V,hV,x,_,hpair⟩ := (hD p).mp hp
    obtain ⟨V',x',hpair',hxA⟩ := (he p hp A).mp hpA
    obtain ⟨hVV,hxx⟩ := hpair'.inj hpair
    subst V'
    subst x'
    exact (hv V hV).2 x A hxA
  obtain ⟨i,hi,hloc⟩ := h.localize ht hh hr ho hc hEK hreg
  obtain ⟨Q,S,b,J,hj⟩ := h.prefixStage ht hh hr hi
  refine ⟨i,hi,?_⟩
  intro V hV x A hxA p q a hp hq hpa hqa hpA
  obtain ⟨c,hc⟩ := pairCode_exists V x
  have hcD : belongs c D := (hD c).mpr ⟨V,hV,x,(hv V hV).1.domain hxA,hc⟩
  have hAE : belongs A E := hF.1.value hcD ((he c hcD A).mpr ⟨V,x,hc,hxA⟩)
  have hd := (hloc i hi (fun _ h => h) Q S b J hj A hAE).1
  exact hd p q a ((hj.restrict.at_iff hh hp a).mpr hpa)
    ((hj.restrict.at_iff hh hq a).mpr hqa) hpA

end Michael.Internal
