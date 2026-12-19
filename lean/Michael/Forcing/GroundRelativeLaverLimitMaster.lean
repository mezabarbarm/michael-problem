module

public import Michael.Forcing.GroundRelativeLaverLimitOrder

/-!
# Completing a scheduled limit fusion

Input: an internal coherent chain of masters with linked decision
threads. Schedule the initial condition, all old dense tests, and one
row of the decision table at a time. Each obligation is tested only on
one prefix, before forming the union. Local row capture is stated in
terms of all compatible decisions; no decision table is assumed closed
under strengthening.

Output: a single supported master below the initial condition, literally
extending every prefix and capturing all rows in the prescribed slalom.
Constructing a chain with the row schedule is a separate obligation.
-/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M]
variable {T C w κ K U γ S L I F A p q B W f H : M}

/-- At one cut, every decision made below the prefix master has the
required property. This is a proposition about the given stage data. -/
def groundLaverLimitScheduled (T S U I F A : M) (test : M → Prop) : Prop :=
  ∃ i p, belongs i I ∧ graphAt F i p ∧
    ∀ s x, belongs s S → groundHistoryLE T i s p → groundLaverLimitRead A i s x →
      belongs x U → test x

variable [M ⊨ ZFC.theory]

namespace groundLaverLocalChain

variable (h : groundLaverLocalChain T C w U γ S L I F A)
  (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ)
  (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L)
include h hm hγ hγκ hS

theorem meet {s : M} {test : M → Prop}
    (hr : ∀ i p, graphAt F i p → groundRestriction p q i)
    (ht : groundLaverLimitScheduled T S U I F A test) (hs : graphAt L s q) :
    ∃ x, belongs x U ∧ test x ∧ groundCompatible L s x := by
  obtain ⟨i,p,hi,hp,hgood⟩ := ht
  obtain ⟨z,x,hzs,hread,hx,hzx⟩ := h.realize_cut hm hγ hγκ hS hr hi hs
  have ho := hm.order hγ hγκ hS
  exact ⟨x,hx,hgood z x (ho.2.1 _ _ hzs).1
    (h.below hS hr (ho.2.2 _ _ _ hzs hs) hp) hread hx,z,hzs,hzx⟩

theorem master (hp : belongs p S)
    (hstart : groundLaverLimitScheduled T S U I F A (fun x => graphAt L x p))
    (hdense : ∀ D, belongs D U → groundDense S L D →
      groundLaverLimitScheduled T S U I F A (fun x => belongs x D)) :
    ∃ q, graphAt L q p ∧ groundMasterOn S L U q ∧
      ∀ i r, graphAt F i r → groundRestriction r q i := by
  obtain ⟨q,⟨hq,hr⟩,_⟩ := h.concatenate hm.omega hγ hS
  refine ⟨q,?_,?_,hr⟩
  · by_contra hnot
    obtain ⟨s,_,hsq,hbad⟩ := hm.separative _ hγ hγκ _ _ hS q p hq hp hnot
    obtain ⟨x,_,hxp,z,hzs,hzx⟩ := h.meet hm hγ hγκ hS hr hstart hsq
    have ho := hm.order hγ hγκ hS
    exact hbad z (ho.2.1 _ _ hzs).1 hzs (ho.2.2 _ _ _ hzx hxp)
  · intro D hd hD s hs
    exact h.meet hm hγ hγκ hS hr (hdense D hd hD) hs

/-- Each row can be scheduled at a different cut. The limit captures
all possible values, not just one chosen value per row. -/
theorem finish (hp : belongs p S)
    (hstart : groundLaverLimitScheduled T S U I F A (fun x => graphAt L x p))
    (hdense : ∀ D, belongs D U → groundDense S L D →
      groundLaverLimitScheduled T S U I F A (fun x => belongs x D))
    (hsl : groundSlalom w f H)
    (hrows : ∀ n, belongs n w → groundLaverLimitScheduled T S U I F A (fun x =>
      ∀ r y, groundDecision L p B W n r y → groundCompatible L r x →
        ∀ D, graphAt H n D → belongs y D)) :
    ∃ q, graphAt L q p ∧ groundMasterOn S L U q ∧
      (∀ i r, graphAt F i r → groundRestriction r q i) ∧ groundThinRows L q w B W f := by
  obtain ⟨q,hqp,hm',hr⟩ := h.master hm hγ hγκ hS hp hstart hdense
  refine ⟨q,hqp,hm',hr,groundThinRows.of_cover hsl ?_⟩
  intro n hn r y hdec D hD
  obtain ⟨x,_,hrow,hcomp⟩ := h.meet hm hγ hγκ hS hr (hrows n hn) hdec.1
  exact hrow r y ⟨(hm.order hγ hγκ hS).2.2 _ _ _ hdec.1 hqp,hdec.2⟩ hcomp D hD

end groundLaverLocalChain

namespace groundLaverLimitChain

variable (h : groundLaverLimitChain T C w U γ S L I F A)
  (hm : groundMasterSystem T C w κ K U) (hγ : ordinalSet γ)
  (hγκ : isSubset γ κ) (hS : groundLayer T C w γ S L)
include h hm hγ hγκ hS

theorem meet {s : M} {test : M → Prop}
    (hr : ∀ i p, graphAt F i p → groundRestriction p q i)
    (ht : groundLaverLimitScheduled T S U I F A test) (hs : graphAt L s q) :
    ∃ x, belongs x U ∧ test x ∧ groundCompatible L s x := by
  exact h.localize.meet hm hγ hγκ hS hr ht hs

theorem master (hp : belongs p S)
    (hstart : groundLaverLimitScheduled T S U I F A (fun x => graphAt L x p))
    (hdense : ∀ D, belongs D U → groundDense S L D →
      groundLaverLimitScheduled T S U I F A (fun x => belongs x D)) :
    ∃ q, graphAt L q p ∧ groundSupported q U ∧ groundMasterOn S L U q ∧
      ∀ i r, graphAt F i r → groundRestriction r q i := by
  obtain ⟨q,⟨hq,hs,hr⟩,_⟩ := h.concatenate hm.omega hγ hS
  refine ⟨q,?_,hs,?_,hr⟩
  · by_contra hnot
    obtain ⟨s,_,hsq,hbad⟩ := hm.separative _ hγ hγκ _ _ hS q p hq hp hnot
    obtain ⟨x,_,hxp,z,hzs,hzx⟩ := h.meet hm hγ hγκ hS hr hstart hsq
    have ho := hm.order hγ hγκ hS
    exact hbad z (ho.2.1 _ _ hzs).1 hzs (ho.2.2 _ _ _ hzx hxp)
  · intro D hd hD s hs
    exact h.meet hm hγ hγκ hS hr (hdense D hd hD) hs

/-- Each row can be scheduled at a different cut. The limit captures
all possible values, not just one chosen value per row. -/
theorem finish (hp : belongs p S)
    (hstart : groundLaverLimitScheduled T S U I F A (fun x => graphAt L x p))
    (hdense : ∀ D, belongs D U → groundDense S L D →
      groundLaverLimitScheduled T S U I F A (fun x => belongs x D))
    (hsl : groundSlalom w f H)
    (hrows : ∀ n, belongs n w → groundLaverLimitScheduled T S U I F A (fun x =>
      ∀ r y, groundDecision L p B W n r y → groundCompatible L r x →
        ∀ D, graphAt H n D → belongs y D)) :
    ∃ q, graphAt L q p ∧ groundSupported q U ∧ groundMasterOn S L U q ∧
      (∀ i r, graphAt F i r → groundRestriction r q i) ∧ groundThinRows L q w B W f := by
  obtain ⟨q,hqp,hs,hm',hr⟩ := h.master hm hγ hγκ hS hp hstart hdense
  refine ⟨q,hqp,hs,hm',hr,groundThinRows.of_cover hsl ?_⟩
  intro n hn r y hdec D hD
  obtain ⟨x,_,hrow,hcomp⟩ := h.meet hm hγ hγκ hS hr (hrows n hn) hdec.1
  exact hrow r y ⟨(hm.order hγ hγκ hS).2.2 _ _ _ hdec.1 hqp,hdec.2⟩ hcomp D hD

omit h hm hγ hγκ hS [M ⊨ ZFC.theory] in
/-- A direct way of supplying the local row hypothesis: a selected
condition itself decides a value from the slalom. -/
theorem schedule_decision {n : M} (hd : groundDecisionRow L p B W n)
    (hs : groundLaverLimitScheduled T S U I F A (fun x =>
      ∃ z, groundDecision L p B W n x z ∧ ∀ D, graphAt H n D → belongs z D)) :
    groundLaverLimitScheduled T S U I F A (fun x =>
      ∀ r y, groundDecision L p B W n r y → groundCompatible L r x →
        ∀ D, graphAt H n D → belongs y D) := by
  obtain ⟨i,a,hi,ha,ht⟩ := hs
  refine ⟨i,a,hi,ha,?_⟩
  intro s x hs hb hr hx r y hy hc D hD
  obtain ⟨z,hz,hgood⟩ := ht s x hs hb hr hx
  exact (hd.1 r y x z hy hz hc).symm ▸ hgood D hD

end groundLaverLimitChain
end Michael.Internal
