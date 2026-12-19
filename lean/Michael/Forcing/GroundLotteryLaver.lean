module

public import Michael.Forcing.GroundLottery
public import Michael.Forcing.GroundLaver
public import Michael.First.GroundLabelCoordinates

/-!
# Laver property of an internal lottery

Below a tagged condition, each decision row is transported exactly
to the corresponding component, with identical sets of possibilities.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {I F Q Z m i P R x p w B W V : M}

def groundLotteryRows (P w B i W V : M) : Prop :=
  ∀ u j a, atomLookup V u j a ↔ belongs u P ∧ belongs j w ∧ belongs a B ∧
    ∃ r, pairCode r i u ∧ atomLookup W r j a

theorem ground_lottery_rows (P w B i W : M) : ∃ V, groundLotteryRows P w B i W V := by
  let φ : Code 4 := exQ (exQ (pairCodeF 3 4 5 ⊓ exQ
    (pairCodeF 6 0 2 ⊓ atomLookupF 1 6 4 5)))
  exact ground_definable_ternary P w B φ ![i,W]
    (fun u j a => ∃ r, pairCode r i u ∧ atomLookup W r j a) (by
      intro u p
      simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_pairCode,realize_atomLookup]
      rfl)

theorem groundLottery.rows (h : groundLottery I F Q Z m)
    (hi : graphAt F i P) (hr : groundInclusionOrder P R)
    (hx : belongs x P) (hp : pairCode p i x) (hv : groundLotteryRows P w B i W V)
    (hd : groundDecisionTable Z p w B W) :
    groundDecisionTable R x w B V := by
  have mem (u r : M) (hu : belongs u P) (he : pairCode r i u) :=
    h.pair_mem (h.1.domain hi) hi hu he
  have lift (u j a : M) (hdec : groundDecision R x B V j u a) :
      ∃ r, pairCode r i u ∧ groundDecision Z p B W j r a := by
    obtain ⟨hu,_,hy⟩ := (hr.at_iff u x).mp hdec.1
    obtain ⟨_,_,ha,r,he,hw⟩ := (hv u j a).mp hdec.2.2
    exact ⟨r,he,(h.pair_iff (mem u r hu he) (mem x p hx hp) he hp).mpr ⟨rfl,hy⟩,ha,hw⟩
  intro j hj
  constructor
  · rintro u a v b ha hb ⟨t,htu,htv⟩
    obtain ⟨r,er,hr'⟩ := lift u j a ha
    obtain ⟨s,es,hs'⟩ := lift v j b hb
    obtain ⟨ht,hu,htu⟩ := (hr.at_iff t u).mp htu
    obtain ⟨_,hv',htv⟩ := (hr.at_iff t v).mp htv
    obtain ⟨q,eq⟩ := pairCode_exists i t
    exact (hd j hj).1 r a s b hr' hs' ⟨q,
      (h.pair_iff (mem t q ht eq) (mem u r hu er) eq er).mpr ⟨rfl,htu⟩,
      (h.pair_iff (mem t q ht eq) (mem v s hv' es) eq es).mpr ⟨rfl,htv⟩⟩
  · intro u hux
    obtain ⟨hu,_,hux⟩ := (hr.at_iff u x).mp hux
    obtain ⟨r,er⟩ := pairCode_exists i u
    obtain ⟨q,a,hqr,hqp,ha,hq⟩ := (hd j hj).2 r
      ((h.pair_iff (mem u r hu er) (mem x p hx hp) er hp).mpr ⟨rfl,hux⟩)
    obtain ⟨hqQ,_,hle⟩ := (h.2.2.2 _ _).mp hqr
    obtain ⟨t,eq,htu⟩ := hle.below er
    have ht := h.payload hqQ eq hi
    exact ⟨t,a,(hr.at_iff t u).mpr ⟨ht,hu,htu⟩,
      (hr.at_iff t x).mpr ⟨ht,hx,fun z hz => hux z (htu z hz)⟩,ha,
      (hv t j a).mpr ⟨ht,hj,ha,q,eq,hq⟩⟩

theorem groundLottery.possibilities {j D : M} (h : groundLottery I F Q Z m)
    (hi : graphAt F i P) (hr : groundInclusionOrder P R)
    (hx : belongs x P) (hp : pairCode p i x) (hv : groundLotteryRows P w B i W V)
    (hj : belongs j w) (hD : groundPossibilities Z p B W j D) :
    groundPossibilities R x B V j D := by
  intro a
  rw [hD a]
  constructor
  · rintro ⟨r,hrp,ha,hw⟩
    obtain ⟨hrQ,_,hle⟩ := (h.2.2.2 _ _).mp hrp
    obtain ⟨u,he,hux⟩ := hle.below hp
    have hu := h.payload hrQ he hi
    exact ⟨u,(hr.at_iff u x).mpr ⟨hu,hx,hux⟩,ha,(hv u j a).mpr ⟨hu,hj,ha,r,he,hw⟩⟩
  · rintro ⟨u,hux,ha,hw⟩
    obtain ⟨hu,_,hux⟩ := (hr.at_iff u x).mp hux
    obtain ⟨_,_,_,r,he,hw⟩ := (hv u j a).mp hw
    have hrQ := h.pair_mem (h.1.domain hi) hi hu he
    have hpQ := h.pair_mem (h.1.domain hi) hi hx hp
    exact ⟨r,(h.pair_iff hrQ hpQ he hp).mpr ⟨rfl,hux⟩,ha,hw⟩

theorem groundLottery.laver (h : groundLottery I F Q Z m)
    (hf : ∀ i P, graphAt F i P → ∃ R, groundInclusionOrder P R ∧ groundLaver P R w)
    (h0 : ∃ i P x, graphAt F i P ∧ belongs x P) : groundLaver Q Z w := by
  intro p hp B W hd hfin f hwidth
  obtain ⟨i,P,x,r,hi,hx,er,hrp⟩ :
      ∃ i P x r, graphAt F i P ∧ belongs x P ∧ pairCode r i x ∧ graphAt Z r p := by
    rcases (h.mem_iff p).mp hp with ⟨i,_,P,x,hi,hx,he⟩|rfl
    · exact ⟨i,P,x,p,hi,hx,he,h.order.1 p hp⟩
    obtain ⟨i,P,x,hi,hx⟩ := h0
    obtain ⟨r,er⟩ := pairCode_exists i x
    exact ⟨i,P,x,r,hi,hx,er,h.order.2.2.2.2 r (h.pair_mem (h.1.domain hi) hi hx er)⟩
  obtain ⟨R,hr,hl⟩ := hf i P hi
  obtain ⟨V,hv⟩ := ground_lottery_rows P w B i W
  have hrows := h.rows hi hr hx er hv (hd.strengthen h.order.preorder hrp)
  have hfin' : groundFiniteRows R x w B V := by
    intro j hj D hD
    obtain ⟨E,hE,_⟩ := ground_possibilities Z r B W j
    have he := h.possibilities hi hr hx er hv hj hE
    obtain rfl : D = E := extensionality fun a => (hD a).trans (he a).symm
    obtain ⟨A,hA,_⟩ := ground_possibilities Z p B W j
    exact (hfin j hj A hA).of_subset (groundPossibilities.mono h.order.preorder hrp hE hA)
  obtain ⟨y,hyx,ht⟩ := hl x hx B V hrows hfin' f hwidth
  obtain ⟨hy,_,hyx⟩ := (hr.at_iff _ _).mp hyx
  obtain ⟨q,eq⟩ := pairCode_exists i y
  have hq := h.pair_mem (h.1.domain hi) hi hy eq
  have hrQ := h.pair_mem (h.1.domain hi) hi hx er
  have hqr := (h.pair_iff hq hrQ eq er).mpr ⟨rfl,hyx⟩
  exact ⟨q,h.order.2.2.1 _ _ _ hqr hrp,
    fun j hj a ha D hD => ht j hj a ha D (h.possibilities hi hr hy eq hv hj hD)⟩

end Michael.Internal
