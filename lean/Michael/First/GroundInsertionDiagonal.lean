module

public import Michael.First.GroundInsertionRecord
public import Michael.Forcing.GroundPathWidth

/-! # Bounds on the delays of an internal family of insertion problems -/

@[expose] public section

set_option autoImplicit false

open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
  {w X A D F g q r z a J : M}

theorem groundGap.restrict_delay (hw : omegaSet w) (hq : functionGraph q w w)
    (hr : functionGraph r w w) (hle : groundEventuallyLE r q w)
    (hg : groundGap w z a q) : groundGap w z a r := by
  intro n hn
  obtain ⟨N,hN,h⟩ := hle
  obtain ⟨K,hK,hnK,hNK⟩ := hw.bound_step hn hN
  obtain ⟨i,j,hki,hij,_,hwin⟩ := hg K hK
  have hi := (show functionOn q w from ⟨w,hq⟩).domain hij
  obtain ⟨t,ht,hit,_⟩ := hr.2 _ hi
  have htj := h i hi (fun hiN => ground_not_self i
    ((hw.member_ordinal hi).1 _ (hki _ hNK) i hiN)) t j hit hij
  exact ⟨i,t,fun d e => hki d (hnK d e),hit,ht,
    fun k x y hik hkt => hwin k x y hik (fun d e => htj _ (hkt d e))⟩

theorem groundGap.shorten_delay (hw : omegaSet w) (hq : functionGraph q w w)
    (hr : functionGraph r w w) (hle : groundUltraAbove q r)
    (hg : groundGap w z a q) : groundGap w z a r := by
  obtain ⟨e,he,_⟩ := hw.1.1
  exact hg.restrict_delay hw hq hr ⟨e,he,fun i _ _ => hle i⟩

theorem ground_insertion_envelope (hw : omegaSet w) (hq : functionGraph q w w)
    (hJ : belongs J w) :
    ∃ r, groundMonPlus w r ∧ groundUltraAbove r q ∧
      ∀ k b, graphAt r k b → isSubset J b := by
  obtain ⟨F,hF,h⟩ := ground_uniformize w (sameF 2 0) ![J] (by
    intro i _
    exact ⟨J,(realize_same _ _ _ _).mpr rfl⟩)
  simp only [realize_same] at h
  have hF' : functionGraph F w w := hF.bounded_by (fun i y e => (show y=J from h _ _ e).symm ▸ hJ)
  obtain ⟨r,hr,hrq,hrF⟩ := ground_pair_envelope hw hq hF'
  refine ⟨r,hr,hrq,fun k b hb => ?_⟩
  obtain ⟨c,hc,_⟩ := hF.entry ((show functionOn r w from ⟨w,hr.1⟩).domain hb)
  exact (show c=J from h k c hc) ▸ hrF _ _ _ hc hb

theorem ground_insertion_range (hF : functionOn F D)
    (hf : ∀ x y, graphAt F x y → functionGraph y w w) :
    ∃ B, surjectiveGraph F D B ∧ ∀ f, belongs f B → functionGraph f w w := by
  obtain ⟨B,hB,_⟩ := hF.range
  refine ⟨B,⟨hF.bounded_by (fun x y e => (hB y).mpr ⟨x,e⟩),?_⟩,?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := (hB _).mp hy
    exact ⟨x,hF.domain hx,hx⟩
  · intro y hy
    obtain ⟨x,hx⟩ := (hB _).mp hy
    exact hf _ _ hx

theorem ground_insertion_finite (hw : omegaSet w) (hD : groundFinite D w)
    (hF : functionOn F D) (hf : ∀ x y, graphAt F x y → functionGraph y w w) :
    ∃ q, groundMonPlus w q ∧ ∀ x y, graphAt F x y → groundUltraAbove q y := by
  obtain ⟨B,hB,he⟩ := ground_insertion_range hF hf
  obtain ⟨b,hb,h⟩ := ground_finite_baire_bound hw (hD.image hB) he
  obtain ⟨q,hq,hqb⟩ := ground_monotone_envelope hw hb
  refine ⟨q,hq,fun x y hxy i t s ht hs => ?_⟩
  have hi := (show functionOn q w from ⟨w,hq.1⟩).domain hs
  obtain ⟨c,_,hc,_⟩ := hb.2 _ hi
  exact fun k e => hqb _ _ _ hc hs k (h y (hB.1.value (hF.domain hxy) hxy) i t c ht hc k e)

/-- Countably many delays, with a prescribed pointwise lower bound. -/
theorem ground_insertion_countable (hw : omegaSet w) (hD : embeds D w)
    (hF : functionOn F D) (hf : ∀ x y, graphAt F x y → functionGraph y w w)
    (hg : functionGraph g w w) :
    ∃ q, groundMonPlus w q ∧ groundUltraAbove q g ∧
      ∀ x y, graphAt F x y → groundEventuallyLE y q w := by
  obtain ⟨B,hB,he⟩ := ground_insertion_range hF hf
  obtain ⟨b,hb,h⟩ := ground_countable_baire_bound hw (hB.reverse.trans hD) he
  obtain ⟨q,hq,hqb,hqg⟩ := ground_pair_envelope hw hb hg
  refine ⟨q,hq,hqg,fun x y hxy => ?_⟩
  obtain ⟨N,hN,hN'⟩ := h y (hB.1.value (hF.domain hxy) hxy)
  refine ⟨N,hN,fun i hi hn t s ht hs => ?_⟩
  obtain ⟨c,_,hc,_⟩ := hb.2 _ hi
  exact fun k e => hqb _ _ _ hc hs k (hN' i hi hn t c ht hc k e)

/-- At the second diagonalization the bound also controls F(k)(k)
pointwise. Eventual domination alone would not suffice. -/
theorem ground_insertion_diagonal (hw : omegaSet w)
    (hF : functionOn F w) (hf : ∀ x y, graphAt F x y → functionGraph y w w) :
    ∃ q, groundMonPlus w q ∧ ∀ k r, graphAt F k r →
      groundEventuallyLE r q w ∧ groundLabelBelow r k q k := by
  let φ : Code 3 := exQ (graphAtF 0 1 3 ⊓ graphAtF 3 1 2)
  obtain ⟨g,hg,he⟩ := ground_uniformize w φ ![F] (by
    intro k hk
    obtain ⟨r,hr,_⟩ := hF.entry hk
    obtain ⟨s,_,hs,_⟩ := (hf _ _ hr).2 _ hk
    simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt]
    exact ⟨s,r,hr,hs⟩)
  simp only [φ,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,realize_graphAt] at he
  have hg' : functionGraph g w w := hg.bounded_by (by
    intro k s hs
    obtain ⟨r,hr,hr'⟩ := he _ _ hs
    exact (hf _ _ hr).value (hg.domain hs) hr')
  obtain ⟨q,hq,hqg,hq'⟩ := ground_insertion_countable hw (embeds.refl w) hF hf hg'
  refine ⟨q,hq,fun k r hr => ⟨hq' k r hr,?_⟩⟩
  intro s b hs hb
  have hk := hF.domain hr
  obtain ⟨t,ht,_⟩ := hg.entry hk
  obtain ⟨r',hr',ht'⟩ := he k t ht
  obtain rfl := hF.single hr hr'
  obtain rfl := (hf _ _ hr).single hk hs ht'
  exact hqg _ _ _ ht hb

end Michael.Internal

