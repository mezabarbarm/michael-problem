module

public import Michael.Forcing.GroundLottery
public import Michael.Forcing.GroundInclusionOrder
public import Michael.Forcing.GroundModelTests

/-! # The selected component of an internal lottery -/

@[expose] public section
set_option autoImplicit false
open BooleanValued.SetTheory
open _root_.FirstOrder.Language

namespace Michael.Internal

universe u
variable {M : Type u} [language.Structure M] [M ⊨ ZFC.theory]
variable {I F Q Z m i A R p x : M} {G : Set M}

theorem groundLottery.generic_component
    (h : groundLottery I F Q Z m) (hG : GroundGeneric Q Z G)
    (hi : belongs i I) (hA : graphAt F i A)
    (hinc : groundInclusionOrder A R) (hp : p ∈ G) (hpx : pairCode p i x) :
    ∃ G', GroundGeneric A R G' ∧
      (∀ x, x ∈ G' ↔ ∃ p ∈ G, pairCode p i x) ∧
      ∀ p, p ∈ G ↔ p = m ∨ ∃ x ∈ G', pairCode p i x := by
  let G' : Set M := {a | ∃ r ∈ G, pairCode r i a}
  have hex (r y : M) (hr : belongs r Q) (hry : pairCode r i y) : belongs y A := by
    rcases (h.mem_iff r).mp hr with ⟨j,_,B,z,hB,hz,hpair⟩ | rfl
    · obtain ⟨rfl,rfl⟩ := hry.inj hpair
      exact (h.1.single hB hA) ▸ hz
    · exact (hry.nonempty h.2.1).elim
  have same (r : M) (hr : r ∈ G) : r = m ∨ ∃ y, pairCode r i y := by
    rcases (h.mem_iff r).mp (hG.domain hr) with ⟨j,_,B,z,hB,hz,hpair⟩ | e
    · obtain ⟨s,hs,hsr,hsp⟩ := hG.directed hr hp
      obtain ⟨t,hti,_⟩ := ((h.2.2.2 _ _).mp hsp).2.2.below hpx
      obtain rfl := ((h.pair_iff (hG.domain hs) (hG.domain hr) hti hpair).mp hsr).1
      exact .inr ⟨z,hpair⟩
    · exact .inl e
  have hmem : ∀ y, y ∈ G' ↔ ∃ r ∈ G, pairCode r i y := fun _ => Iff.rfl
  have hdom (y : M) (hy : y ∈ G') : belongs y A := by
    obtain ⟨r,hr,hry⟩ := (hmem y).mp hy
    exact hex r y (hG.domain hr) hry
  refine ⟨G',⟨(fun {_} h => hdom _ h),⟨x,(hmem x).mpr ⟨p,hp,hpx⟩⟩,?_,?_,?_⟩,hmem,?_⟩
  · intro y z hy hyz
    obtain ⟨_,hz,hyz'⟩ := (hinc.at_iff _ _).mp hyz
    obtain ⟨r,hr,hry⟩ := (hmem y).mp hy
    obtain ⟨s,hs⟩ := pairCode_exists i z
    have hsr := (h.pair_iff (hG.domain hr) (h.pair_mem hi hA hz hs) hry hs).mpr ⟨rfl,hyz'⟩
    exact (hmem z).mpr ⟨s,hG.upward hr hsr,hs⟩
  · intro y z hy hz
    obtain ⟨r,hr,hry⟩ := (hmem y).mp hy
    obtain ⟨s,hs,hsz⟩ := (hmem z).mp hz
    obtain ⟨u,hu,hur,hus⟩ := hG.directed hr hs
    obtain ⟨v,hv,hvy⟩ := ((h.2.2.2 _ _).mp hur).2.2.below hry
    have hvz := ((h.pair_iff (hG.domain hu) (hG.domain hs) hv hsz).mp hus).2
    have hv' := hex u v (hG.domain hu) hv
    exact ⟨v,(hmem v).mpr ⟨u,hu,hv⟩,
      (hinc.at_iff _ _).mpr ⟨hv',hdom y hy,hvy⟩,(hinc.at_iff _ _).mpr ⟨hv',hdom z hz,hvz⟩⟩
  · intro D hD
    obtain ⟨E,hE⟩ := ground_separate Q (exQ (belongsF 3 0 ⊓ pairCodeF 2 1 3)) ![D,i]
    have he (r : M) : belongs r E ↔ belongs r Q ∧ ∃ y, belongs y D ∧ pairCode r i y := by
      simp only [hE,exQ,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
        realize_belongs,realize_pairCode]
      rfl
    obtain ⟨r,hr,hrE⟩ := hG.local_meet h.order.preorder hp E (by
      intro s hs hsp
      obtain ⟨y,hsy,_⟩ := ((h.2.2.2 _ _).mp hsp).2.2.below hpx
      have hy := hex s y hs hsy
      obtain ⟨z,hz,hzy⟩ := hD.2 y hy
      obtain ⟨u,huz⟩ := pairCode_exists i z
      have hu := h.pair_mem hi hA (hD.1 _ hz) huz
      exact ⟨u,(h.pair_iff hu hs huz hsy).mpr ⟨rfl,((hinc.at_iff _ _).mp hzy).2.2⟩,
        (he u).mpr ⟨hu,z,hz,huz⟩⟩)
    obtain ⟨_,y,hy,hry⟩ := (he r).mp hrE
    exact ⟨y,(hmem y).mpr ⟨r,hr,hry⟩,hy⟩
  · intro r
    constructor
    · intro hr
      rcases same r hr with e | ⟨y,hy⟩
      · exact .inl e
      · exact .inr ⟨y,(hmem y).mpr ⟨r,hr,hy⟩,hy⟩
    · rintro (rfl | ⟨y,hy,hry⟩)
      · exact hG.upward hp (h.order.2.2.2.2 p (hG.domain hp))
      · obtain ⟨s,hs,hsy⟩ := (hmem y).mp hy
        exact (hry.unique hsy).symm ▸ hs

end Michael.Internal
